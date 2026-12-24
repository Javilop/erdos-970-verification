import Target970
import SignedIntervals
import DivisorRuns
import OAI.NumberTheory.Jacobsthal.Conclusions.JacobsthalFinite
import OAI.NumberTheory.Jacobsthal.Conclusions.IteratedLogModel
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Erdős 970

OpenAI proves the two bounds by producing an admissible interval length.
Rahil Banthia proves the fixed logarithmic gain. H. J. van Veen and
Erdős Problem a Day previously supplied minimum-based transfers.
Here we also check both directions, attainability, the exact relation to
positive runs and residue coverings, and elementary lower and endpoint tests.
-/

set_option autoImplicit false

open Filter Asymptotics
namespace Erdos970
namespace Bridge

open OAI.Erdos970.NumberTheoryLean

theorem predicate_oai : IsJacobsthalBound = Targets.IsJacobsthalBound := rfl
theorem predicate_gain : IsJacobsthalBound = LogGain.GeneralK.IsJacobsthalBound := rfl
theorem height_gain : jacobsthalFunction = LogGain.GeneralK.jacobsthalFunction := rfl

/-- An explicit finite bound ensures that the infimum is over a nonempty set. -/
theorem finite (k : ℕ) : IsJacobsthalBound k ((k + 1) * (k + 1).factorial) :=
  JacobsthalFinite.factorial_isJacobsthalBound k

theorem attained (k : ℕ) : IsJacobsthalBound k (jacobsthalFunction k) :=
  Nat.sInf_mem (s := {m : ℕ | IsJacobsthalBound k m}) ⟨_, finite k⟩

/-- An interval length works if and only if it is at least the stated minimum. -/
theorem bound_iff (k m : ℕ) : IsJacobsthalBound k m ↔ jacobsthalFunction k ≤ m := by
  constructor
  · intro hm
    exact Nat.sInf_le hm
  · intro hm n hn hk a
    obtain ⟨i, hi, hc⟩ := attained k n hn hk a
    exact ⟨i, hi.trans_le hm, hc⟩

theorem positive (k : ℕ) : 0 < jacobsthalFunction k := by
  obtain ⟨i, hi, _⟩ := attained k 1 one_pos (by simp) 0
  exact Nat.zero_lt_of_lt hi

theorem at_zero : jacobsthalFunction 0 = 1 := by
  apply le_antisymm _ (positive 0)
  exact (bound_iff 0 1).mp (by simpa using finite 0)

/-- The restriction to strictly positive k in the two uniform bounds is necessary. -/
theorem cannot_include_zero :
    ¬ ∃ C : ℝ, ∀ k : ℕ, (jacobsthalFunction k : ℝ) ≤ C * k ^ 2 := by
  rintro ⟨C, h⟩
  have bad := h 0
  norm_num [at_zero] at bad

theorem monotone : Monotone jacobsthalFunction := by
  intro k l h
  exact (bound_iff k _).mp fun n hn hk => attained l n hn (hk.trans h)

/-- Signed starts, positive runs and arbitrary residue classes give the same obstruction. -/
theorem covered_iff (k m : ℕ) :
    LogGain.GeneralK.CoveredBy k m ↔ m < jacobsthalFunction k := by
  rw [← not_le, ← bound_iff]
  constructor
  · intro hcover h
    obtain ⟨d, s, hd, hk, hbad⟩ := (LogGain.GeneralK.covered_iff_noncoprime k m).mp hcover
    obtain ⟨i, hi, hcop⟩ := h d hd hk ((s : ℤ) + 1)
    have he : ((s : ℤ) + 1 + i).natAbs = s + (i + 1) := by omega
    rw [he] at hcop
    exact hbad (i + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos _, hi⟩) hcop
  · exact fun h => LogGain.GeneralK.cover_of_failed_bound h

theorem run_iff (k m : ℕ) :
    LogGain.GeneralK.NonCoprimeRun k m ↔ m < jacobsthalFunction k :=
  (LogGain.GeneralK.covered_iff_noncoprime k m).symm.trans (covered_iff k m)

theorem longest (k : ℕ) :
    IsGreatest {m | LogGain.GeneralK.CoveredBy k m} (jacobsthalFunction k - 1) := by
  have hp := positive k
  constructor
  · exact (covered_iff _ _).mpr (by omega)
  · intro m hm
    have := (covered_iff k m).mp hm
    omega

theorem height_eq_max (k : ℕ) : LogGain.GeneralK.H k = jacobsthalFunction k := by
  unfold LogGain.GeneralK.H
  apply IsGreatest.csSup_eq
  constructor
  · have := positive k
    exact ⟨jacobsthalFunction k - 1, by omega, (longest k).1⟩
  · rintro d ⟨m, rfl, hm⟩
    exact (covered_iff k m).mp hm

theorem height_eq_run_max (k : ℕ) :
    LogGain.GeneralK.jacobsthalMax k = jacobsthalFunction k :=
  (LogGain.GeneralK.jacobsthalMax_eq_H k).trans (height_eq_max k)

/-- There are at most k primes up to 2k. Map a prime p to ⌊(p−1)/2⌋. -/
theorem factorial_card (k : ℕ) : (2 * k).factorial.primeFactors.card ≤ k := by
  let S := (2 * k).factorial.primeFactors
  have data (p : ℕ) (hp : p ∈ S) : p.Prime ∧ p ≤ 2 * k := by
    obtain ⟨h, hd, _⟩ := Nat.mem_primeFactors.mp hp
    exact ⟨h, h.dvd_factorial.mp hd⟩
  refine le_trans (Finset.card_le_card_of_injOn (s := S) (t := Finset.range k)
    (fun p => (p - 1) / 2) ?_ ?_) (Finset.card_range k).le
  · intro p hp
    obtain ⟨h, hi⟩ := data p hp
    have := h.two_le
    exact Finset.mem_range.mpr (show (p - 1) / 2 < k by omega)
  · intro p hp q hq he
    have hp' := (data p hp).1
    have hq' := (data q hq).1
    have hp2 := hp'.two_le
    have hq2 := hq'.two_le
    have hp3 := hp'.eq_two_or_odd
    have hq3 := hq'.eq_two_or_odd
    dsimp only at he
    omega

/-- Every integer from 2 through 2k divides (2k)!, yielding a uniform lower bound. -/
theorem lower (k : ℕ) : 2 * k ≤ jacobsthalFunction k := by
  by_contra! h
  obtain ⟨i, hi, hcop⟩ :=
    attained k (2 * k).factorial (Nat.factorial_pos _) (factorial_card k) 2
  rw [show ((2 : ℤ) + i).natAbs = 2 + i by omega] at hcop
  have hd : 2 + i ∣ (2 * k).factorial := Nat.dvd_factorial (by omega) (by omega)
  have := hcop.eq_one_of_dvd hd
  omega

theorem at_one : jacobsthalFunction 1 = 2 := by
  apply le_antisymm _ (lower 1)
  by_contra! h
  obtain ⟨P, a, hk, hp, hall⟩ := (covered_iff 1 2).mpr h
  obtain ⟨p, hpP, h1⟩ := hall 1 (by simp)
  obtain ⟨q, hqP, h2⟩ := hall 2 (by simp)
  obtain rfl := Finset.card_le_one.mp hk p hpP q hqP
  have he : 1 ≡ 2 [MOD p] := h1.trans h2.symm
  have hd : p ∣ 1 := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 2)).mp he
  exact (hp p hpP).ne_one (Nat.dvd_one.mp hd)

/-- A single equivalence works for either analytic scale and an arbitrary constant. -/
theorem witness_iff (k : ℕ) (u : ℝ) :
    (∃ m : ℕ, Targets.IsJacobsthalBound k m ∧ (m : ℝ) ≤ u) ↔
      (jacobsthalFunction k : ℝ) ≤ u := by
  constructor
  · rintro ⟨m, hm, hu⟩
    exact (Nat.cast_le.mpr ((bound_iff k m).mp hm)).trans hu
  · exact fun h => ⟨jacobsthalFunction k, attained k, h⟩

theorem quadratic_iff : Targets.JacobsthalQuadratic ↔ Quadratic := by
  simp only [Targets.JacobsthalQuadratic, Quadratic, witness_iff]

theorem iterated_iff : Targets.JacobsthalIteratedLog ↔ IteratedLog := by
  simp only [Targets.JacobsthalIteratedLog, IteratedLog, witness_iff]

/-- Recover an actual coprime offset with the logarithmic gain from the minimum bound. -/
theorem offsets_of_gain (h : LogarithmicGain) :
    ∃ C > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
      ∀ a : ℤ, ∃ i : ℕ, (i : ℝ) < C * ((k : ℝ) ^ 2 / (Real.log k) ^ (1 / 8 : ℝ)) ∧
        (a + i).natAbs.Coprime n := by
  unfold LogarithmicGain at h
  obtain ⟨C, hC, hbound⟩ := isBigO_iff'.mp h
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop 1] with k hb hk
  intro n hn hcard a
  obtain ⟨i, hi, hcop⟩ := attained k n hn hcard a
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ k by exact_mod_cast hk)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg
    (div_nonneg (sq_nonneg _) (Real.rpow_nonneg hl _))] at hb
  exact ⟨i, lt_of_lt_of_le (Nat.cast_lt.mpr hi) hb, hcop⟩

/-- Banthia's comparison uses log log k. Transfer it to the catalogue's exact scale. -/
theorem shifted_gain
    (h : (fun k : ℕ => (jacobsthalFunction k : ℝ)) =o[atTop]
      (fun k : ℕ => (k : ℝ)^2 / (Real.log (Real.log k))^2)) :
    (fun k : ℕ => (jacobsthalFunction k : ℝ)) =o[atTop]
      (fun k : ℕ => (k : ℝ)^2 / (Real.log (Real.log (3 * k)))^2) := by
  refine h.trans_isBigO (IsBigO.of_bound 4 ?_)
  have ht := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 2, eventually_ge_atTop 3] with k hl hk
  change (2 : ℝ) ≤ Real.log k at hl
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have h1 : 0 < Real.log (Real.log k) := Real.log_pos (by linarith)
  have hlo : Real.log k ≤ Real.log (3 * (k : ℝ)) := Real.log_le_log hk0 (by linarith)
  have h2 : 0 < Real.log (Real.log (3 * (k : ℝ))) := Real.log_pos (by linarith)
  have hu : Real.log (3 * (k : ℝ)) ≤ 2 * Real.log k := by
    rw [Real.log_mul (by norm_num) hk0.ne']
    linarith [Real.log_le_log (by norm_num) hk3]
  have hll : Real.log (Real.log (3 * (k : ℝ))) ≤ 2 * Real.log (Real.log k) := by
    calc
      _ ≤ Real.log (2 * Real.log k) := Real.log_le_log (by linarith) hu
      _ = Real.log 2 + Real.log (Real.log k) := Real.log_mul (by norm_num) (by linarith)
      _ ≤ _ := by linarith [Real.log_le_log (by norm_num) hl]
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)),
    Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)),
    ← mul_div_assoc, div_le_div_iff₀ (sq_pos_of_pos h1) (sq_pos_of_pos h2)]
  calc
    _ ≤ (k : ℝ)^2 * (2 * Real.log (Real.log k))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h2.le hll 2) (sq_nonneg _)
    _ = _ := by ring

end Bridge
end Erdos970

#print axioms Erdos970.Bridge.predicate_oai
#print axioms Erdos970.Bridge.predicate_gain
#print axioms Erdos970.Bridge.height_gain
#print axioms Erdos970.Bridge.finite
#print axioms Erdos970.Bridge.attained
#print axioms Erdos970.Bridge.bound_iff
#print axioms Erdos970.Bridge.positive
#print axioms Erdos970.Bridge.at_zero
#print axioms Erdos970.Bridge.cannot_include_zero
#print axioms Erdos970.Bridge.monotone
#print axioms Erdos970.Bridge.covered_iff
#print axioms Erdos970.Bridge.run_iff
#print axioms Erdos970.Bridge.longest
#print axioms Erdos970.Bridge.height_eq_max
#print axioms Erdos970.Bridge.height_eq_run_max
#print axioms Erdos970.Bridge.factorial_card
#print axioms Erdos970.Bridge.lower
#print axioms Erdos970.Bridge.at_one
#print axioms Erdos970.Bridge.witness_iff
#print axioms Erdos970.Bridge.quadratic_iff
#print axioms Erdos970.Bridge.iterated_iff
#print axioms Erdos970.Bridge.offsets_of_gain
#print axioms Erdos970.Bridge.shifted_gain
