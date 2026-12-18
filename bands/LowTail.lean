import Crossing
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Ring

/-!
Exponential lower-tail bound for the independent sum of bounded local
intensities. Each factor may have its own state type and probability law.
The proof uses only finite sums and products.
-/
namespace Bands
open Finset
open scoped Classical
noncomputable section

private theorem decay {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    Real.exp (-t) ≤ 1 - t / 2 := by
  rw [Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp t)
    (by linarith : 0 ≤ 1 - t/2)
  linarith [mul_nonneg ht (sub_nonneg.mpr hu)]

private theorem laplace {V : Type} [Fintype V] (p D : V → ℝ) (K : ℝ)
    (hp : ∀ x, 0 ≤ p x) (mass : ∑ x, p x = 1) (hK : 0 < K)
    (hn : ∀ x, 0 ≤ D x) (hu : ∀ x, D x ≤ K) :
    ∑ x, Real.exp (-(D x * K⁻¹)) * p x ≤
      Real.exp (-((∑ x, p x * D x) * (K⁻¹/2))) := by
  calc
    _ ≤ ∑ x, (p x - p x * D x * (K⁻¹/2)) := by
      apply sum_le_sum
      intro x _
      have hi : D x * K⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv,div_le_iff₀ hK,one_mul]
        exact hu x
      have ht := decay (mul_nonneg (hn x) (inv_nonneg.mpr hK.le)) hi
      exact (mul_le_mul_of_nonneg_right ht (hp x)).trans_eq (by ring)
    _ = -((∑ x, p x * D x) * (K⁻¹/2)) + 1 := by
      rw [sum_sub_distrib, ← sum_mul, mass]
      ring
    _ ≤ _ := Real.add_one_le_exp _

variable {ι : Type} [Fintype ι] {X : ι → Type} [∀ i, Fintype (X i)]

theorem prod_mass (p : ∀ i, X i → ℝ) (mass : ∀ i, ∑ x, p i x = 1) :
    (∑ x : ∀ i, X i, ∏ i, p i (x i)) = 1 := by
  rw [← Fintype.prod_sum p]
  simp [mass]

theorem low_tail_exp (p D : ∀ i, X i → ℝ) (K R : ℝ)
    (hp : ∀ i x, 0 ≤ p i x) (mass : ∀ i, ∑ x, p i x = 1)
    (hK : 0 < K) (hn : ∀ i x, 0 ≤ D i x) (hu : ∀ i x, D i x ≤ K)
    (mean : (∑ i, ∑ x, p i x * D i x) = 8*R) :
    (∑ x : ∀ i, X i, step ((∑ i, D i (x i)) < 2*R) * (∏ i, p i (x i))) ≤
      Real.exp (-(2*R/K)) := by
  let f (i : ι) (x : X i) := Real.exp (-(D i x * K⁻¹)) * p i x
  let g (i : ι) := -((∑ x, p i x * D i x) * (K⁻¹/2))
  have prod_bound : (∏ i, ∑ x, f i x) ≤ ∏ i, Real.exp (g i) := by
    apply prod_le_prod₀
    · intro i _
      exact sum_nonneg (fun x _ => mul_nonneg (Real.exp_pos _).le (hp i x))
    exact fun i _ => laplace (p i) (D i) K (hp i) (mass i) hK (hn i) (hu i)
  calc
    _ ≤ Real.exp (2*R/K) * ∑ x : ∀ i, X i, ∏ i, f i (x i) := by
      rw [mul_sum]
      apply sum_le_sum
      intro x _
      unfold f
      rw [prod_mul_distrib, ← Real.exp_sum, sum_neg_distrib, ← sum_mul,
        ← mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_right _ (prod_nonneg (fun i _ => hp i (x i)))
      unfold step
      split
      · rename_i h
        apply Real.one_le_exp_iff.mpr
        rw [div_eq_mul_inv, ← sub_eq_add_neg, ← sub_mul]
        exact mul_nonneg (sub_nonneg.mpr h.le) (inv_nonneg.mpr hK.le)
      exact (Real.exp_pos _).le
    _ ≤ Real.exp (2*R/K) * ∏ i, Real.exp (g i) := by
      rw [← Fintype.prod_sum f]
      exact mul_le_mul_of_nonneg_left prod_bound (Real.exp_pos _).le
    _ = _ := by
      unfold g
      rw [← Real.exp_sum, sum_neg_distrib, ← sum_mul, mean, ← Real.exp_add]
      congr 1
      ring

theorem low_tail (p D : ∀ i, X i → ℝ) (K R : ℝ)
    (hp : ∀ i x, 0 ≤ p i x) (mass : ∀ i, ∑ x, p i x = 1)
    (hK : 2 ≤ K) (hn : ∀ i x, 0 ≤ D i x) (hu : ∀ i x, D i x ≤ K)
    (hR : 1 ≤ R) (mean : (∑ i, ∑ x, p i x * D i x) = 8*R) :
    (∑ x : ∀ i, X i, step ((∑ i, D i (x i)) < 2*R) * (∏ i, p i (x i))) ≤
      K^2 / R^2 := by
  have Kp : 0 < K := by linarith
  have Rp : 0 < R := by linarith
  apply (low_tail_exp p D K R hp mass Kp hn hu mean).trans
  have aux : Real.exp (-(R/K)) ≤ K/R := by
    rw [Real.exp_neg]
    have lower : R/K ≤ Real.exp (R/K) := by linarith [Real.add_one_le_exp (R/K)]
    simpa only [inv_div] using inv_anti₀ (div_pos Rp Kp) lower
  rw [show -(2*R/K) = -(R/K) + -(R/K) by ring, Real.exp_add, ← div_pow, sq]
  exact mul_self_le_mul_self (Real.exp_pos _).le aux

#print axioms prod_mass
#print axioms low_tail_exp
#print axioms low_tail
end
end Bands
