import Bridge970
import OAI.NumberTheory.Jacobsthal.Main
import Comparison

/-! Discharge the analytic inputs using the original OpenAI and Rahil Banthia proofs. -/
set_option autoImplicit false

open Filter Asymptotics
namespace Erdos970

theorem erdos_970 : Quadratic :=
  Bridge.quadratic_iff.mp OAI.Erdos970.Erdos970Final.erdos_970_quadratic

theorem erdos_970.variants.iterated_log : IteratedLog :=
  Bridge.iterated_iff.mp OAI.Erdos970.Erdos970Final.erdos_970_iterated_log

theorem erdos_970.variants.logarithmic_gain : LogarithmicGain :=
  LogGain.GeneralK.signed_jacobsthal_log_1_8

theorem gain_offsets :
    ∃ C > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
      ∀ a : ℤ, ∃ i : ℕ, (i : ℝ) < C * ((k : ℝ) ^ 2 / (Real.log k) ^ (1 / 8 : ℝ)) ∧
        (a + i).natAbs.Coprime n :=
  Bridge.offsets_of_gain erdos_970.variants.logarithmic_gain

theorem strict_gain :
    (fun k : ℕ => (jacobsthalFunction k : ℝ)) =o[atTop]
      (fun k : ℕ => (k : ℝ)^2 / (Real.log (Real.log k))^2) :=
  LogGain.strictly_improves_jacobsthal_bound

theorem strict_catalogue_gain :
    (fun k : ℕ => (jacobsthalFunction k : ℝ)) =o[atTop]
      (fun k : ℕ => (k : ℝ)^2 / (Real.log (Real.log (3 * k)))^2) :=
  Bridge.shifted_gain strict_gain

end Erdos970

#print axioms OAI.Erdos970.Erdos970Final.erdos_970_quadratic
#print axioms OAI.Erdos970.Erdos970Final.erdos_970_iterated_log
#print axioms LogGain.GeneralK.signed_jacobsthal_log_1_8
#print axioms LogGain.strictly_improves_jacobsthal_bound
#print axioms Erdos970.erdos_970
#print axioms Erdos970.erdos_970.variants.iterated_log
#print axioms Erdos970.erdos_970.variants.logarithmic_gain
#print axioms Erdos970.gain_offsets
#print axioms Erdos970.strict_gain
#print axioms Erdos970.strict_catalogue_gain
