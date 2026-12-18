import Crossing
import Mathlib.Analysis.Complex.Exponential

/-!
A finite geometric estimate for the cost of sign errors. The two unit
bands at distance n from zero are [n,n+1) and [-n-1,-n). Every point
charges precisely one such band, including points on integer boundaries.
-/
namespace Bands
open Finset
noncomputable section

def bandCost (k : ℝ) : ℝ := 2 / (1 - Real.exp (-k/2))

theorem bandCost_nonneg {k : ℝ} (hk : 0 < k) : 0 ≤ bandCost k := by
  exact div_nonneg (by norm_num)
    (sub_nonneg.mpr (Real.exp_lt_one_iff.mpr (by linarith : -k / 2 < 0)).le)

private theorem locate {t : ℝ} (N : ℕ) (lo : -(N : ℝ) ≤ t) (hi : t < N) :
    ∃ n ∈ range N, (n : ℝ) ≤ |t| ∧
      (((n : ℝ) ≤ t ∧ t < n + 1) ∨ (-(n : ℝ) - 1 ≤ t ∧ t < -(n : ℝ))) := by
  induction N with
  | zero => push_cast at lo hi; linarith
  | succ N ih =>
    push_cast at lo hi
    by_cases right : (N : ℝ) ≤ t
    · exact ⟨N,mem_range.mpr (Nat.lt_succ_self _),right.trans (le_abs_self _),Or.inl ⟨right,hi⟩⟩
    by_cases left : t < -(N : ℝ)
    · exact ⟨N,mem_range.mpr (Nat.lt_succ_self _),
        le_trans (by linarith : (N : ℝ) ≤ -t) (neg_le_abs _),Or.inr ⟨by linarith,left⟩⟩
    obtain ⟨n,hn,h⟩ := ih (le_of_not_gt left) (lt_of_not_ge right)
    exact ⟨n,mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hn)),h⟩

theorem band_sum {V : Type} [Fintype V] (μ z : V → ℝ) (W k : ℝ)
    (hm : ∀ x, 0 ≤ μ x) (hk : 0 < k) (hw : 0 ≤ W)
    (bands : ∀ u : ℝ, (∑ x, step (middle (fun v => z v - u) x) * μ x) ≤ W) :
    (∑ x, μ x * Real.exp (-k * |z x| / 2)) ≤ bandCost k * W := by
  obtain ⟨N,hN⟩ := exists_nat_gt (∑ x, |z x|)
  let q := Real.exp (-k / 2)
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have qlt : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let b (u : ℝ) (x : V) := step (middle (fun v => z v - u) x) * μ x
  have bn (u : ℝ) (x : V) : 0 ≤ b u x := mul_nonneg (step_nonneg _) (hm x)
  calc
    _ ≤ ∑ x, ∑ n ∈ range N, (b (n + 1/2) x + b (-(n : ℝ) - 1/2) x) * q^n := by
      apply sum_le_sum
      intro x _
      have hz : |z x| < N := lt_of_le_of_lt
        (single_le_sum (f := fun v => |z v|) (fun _ _ => abs_nonneg _) (mem_univ x)) hN
      obtain ⟨n,hn,dist,h⟩ := locate N (abs_lt.mp hz).1.le (abs_lt.mp hz).2
      apply le_trans _ (single_le_sum (fun m _ =>
        mul_nonneg (add_nonneg (bn _ x) (bn _ x)) (pow_nonneg hq m)) hn)
      apply mul_le_mul _ _ (Real.exp_pos _).le (add_nonneg (bn _ x) (bn _ x))
      · rcases h with h | h
        · have mid : middle (fun v => z v - (n + 1/2)) x := by
            unfold middle
            constructor <;> linarith
          apply le_add_of_le_of_nonneg _ (bn _ x)
          simp only [b,step,ite_eq_left mid,one_mul,le_refl]
        · have mid : middle (fun v => z v - (-(n : ℝ) - 1/2)) x := by
            unfold middle
            constructor <;> linarith
          apply le_add_of_nonneg_of_le (bn _ x)
          simp only [b,step,ite_eq_left mid,one_mul,le_refl]
      · unfold q
        rw [← Real.exp_nat_mul, Real.exp_le_exp]
        linarith [mul_le_mul_of_nonneg_left dist hk.le]
    _ ≤ ∑ n ∈ range N, (W+W) * q^n := by
      rw [sum_comm]
      apply sum_le_sum
      intro n _
      rw [← sum_mul, sum_add_distrib]
      exact mul_le_mul_of_nonneg_right (add_le_add (bands _) (bands _)) (pow_nonneg hq n)
    _ ≤ bandCost k * W := by
      rw [← mul_sum,bandCost,div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr qlt),
        mul_assoc,geom_sum_mul_neg]
      linarith [mul_nonneg hw (pow_nonneg hq N)]

#print axioms bandCost_nonneg
#print axioms band_sum
end
end Bands
