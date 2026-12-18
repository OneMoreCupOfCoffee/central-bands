import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Multipliers on a product with a chain of m+1 levels. The chain coordinates
are i=0,...,m, centered at m/2. Boundary slot i is the vertical inflow at
level i and slot i+1 is its outflow. Both exterior slots vanish.
-/
namespace Bands
open Finset
noncomputable section

def c (m i : ℕ) : ℝ := (i : ℝ) - (m : ℝ)/2

def factor (m : ℕ) (d : ℝ) (i : ℕ) : ℝ := d + c m i / 2

def pref (m : ℕ) (d : ℝ) (k : ℕ) : ℝ := ∏ j ∈ range k, factor m d j

def r (m : ℕ) (d : ℝ) (i : ℕ) : ℝ :=
  pref m d i * pref m d (m-i) / pref m d (m+1)

def vertical (m : ℕ) (d : ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => 1 - (d + c m i/2) * r m d i

variable {m i : ℕ} {d : ℝ}

theorem factor_pos (hd : (m : ℝ) < 4*d) (i : ℕ) : 0 < factor m d i := by
  unfold factor c
  linarith only [hd,Nat.cast_nonneg (α:=ℝ) i]

theorem pref_pos (hd : (m : ℝ) < 4*d) (i : ℕ) : 0 < pref m d i :=
  prod_pos (fun j _ => factor_pos hd j)

theorem pref_succ (m : ℕ) (d : ℝ) (i : ℕ) :
    pref m d (i+1) = pref m d i * factor m d i := prod_range_succ _ _

theorem pref_mul_le (hd : (m : ℝ) < 4*d) (i j : ℕ) :
    pref m d i * pref m d j ≤ pref m d (i+j) := by
  unfold pref
  rw [prod_range_add]
  refine mul_le_mul_of_nonneg_left ?_ (pref_pos hd i).le
  refine prod_le_prod₀ (fun k _ => (factor_pos hd k).le) (fun k _ => ?_)
  unfold factor c
  rw [Nat.cast_add]
  linarith only [Nat.cast_nonneg (α:=ℝ) i]

theorem r_pos (hd : (m : ℝ) < 4*d) (i : ℕ) : 0 < r m d i :=
  div_pos (mul_pos (pref_pos hd i) (pref_pos hd (m-i))) (pref_pos hd (m+1))

theorem r_symm (d : ℝ) (hi : i ≤ m) : r m d (m-i) = r m d i := by
  unfold r
  rw [Nat.sub_sub_self hi,mul_comm]

theorem r_end (hd : (m : ℝ) < 4*d) : (d + c m m/2) * r m d m = 1 := by
  change factor m d m * _ = _
  rw [r, Nat.sub_self, show pref m d 0 = 1 by simp [pref],
    mul_one, ← mul_div_assoc, mul_comm, ← pref_succ, div_self (pref_pos hd _).ne']

theorem factor_reflect (d : ℝ) (hi : i ≤ m) : factor m d (m-i) = d - c m i/2 := by
  unfold factor c
  rw [Nat.cast_sub hi]
  ring

/-- Both descriptions of the interface between consecutive levels agree. -/
theorem r_step (d : ℝ) (hi : i < m) :
    (d + c m i/2) * r m d i = (d - c m (i+1)/2) * r m d (i+1) := by
  rw [← factor_reflect d hi, r, r, pref_succ m d i]
  have split : pref m d (m-i) = pref m d (m-(i+1)) * factor m d (m-(i+1)) := by
    rw [← pref_succ, show m - (i+1) + 1 = m-i by omega]
  rw [split]
  unfold factor
  ring

theorem r_le_end (hd : (m : ℝ) < 4*d) (hi : i ≤ m) : r m d i ≤ r m d m := by
  unfold r
  rw [Nat.sub_self,show pref m d 0 = 1 by simp [pref],mul_one]
  apply div_le_div_of_nonneg_right _ (pref_pos hd _).le
  simpa only [Nat.add_sub_of_le hi] using pref_mul_le hd i (m-i)

theorem r_le (hd : (m : ℝ) < 4*d) (hi : i ≤ m) : r m d i ≤ 1/d := by
  have pos : 0 < d := by linarith only [hd,Nat.cast_nonneg (α:=ℝ) m]
  apply (r_le_end hd hi).trans
  rw [le_div_iff₀' pos]
  refine le_trans ?_ (r_end hd).le
  apply mul_le_mul_of_nonneg_right _ (r_pos hd _).le
  unfold c
  linarith only [Nat.cast_nonneg (α:=ℝ) m]

theorem vertical_start (m : ℕ) (d : ℝ) : vertical m d 0 = 0 := rfl

theorem vertical_end (hd : (m : ℝ) < 4*d) : vertical m d (m+1) = 0 := by
  rw [vertical,r_end hd,sub_self]

theorem vertical_bounds (hd : (m : ℝ) < 4*d) (hi : i ≤ m+1) :
    0 ≤ vertical m d i ∧ vertical m d i ≤ 1 := by
  cases i with
  | zero => simp [vertical]
  | succ j =>
    have hj := Nat.le_of_succ_le_succ hi
    rw [vertical]
    refine ⟨sub_nonneg.mpr ?_,sub_le_self _ (mul_nonneg (factor_pos hd j).le (r_pos hd _).le)⟩
    refine le_trans ?_ (r_end hd).le
    refine mul_le_mul ?_ (r_le_end hd hj) (r_pos hd j).le (factor_pos hd m).le
    unfold c
    linarith only [Nat.cast_le (α:=ℝ) |>.mpr hj]

theorem vertical_in (hd : (m : ℝ) < 4*d) (hi : i ≤ m) :
    vertical m d i = 1 - (d - c m i/2) * r m d i := by
  cases i with
  | zero =>
    have eq : d - c m 0/2 = d + c m m/2 := by unfold c; push_cast; ring
    rw [vertical,eq,← r_symm d (Nat.zero_le m),Nat.sub_zero,r_end hd,sub_self]
  | succ j =>
    rw [vertical,r_step d (Nat.lt_of_succ_le hi)]

/-- These are the nominal flows at a vertex. Actual horizontal inflow
may use multipliers evaluated at neighboring d values. -/
theorem balance (hd : (m : ℝ) < 4*d) (hi : i ≤ m) (Y : ℝ) :
    (d + Y/2) * r m d i + vertical m d i = 1 + (Y+c m i)*r m d i/2 ∧
    (d - Y/2) * r m d i + vertical m d (i+1) = 1 - (Y+c m i)*r m d i/2 := by
  rw [vertical_in hd hi,vertical]
  constructor <;> ring

/-- At every position the denominator of the product factor exceeds the
numerator by exactly the same quantity. -/
theorem factor_gap (m : ℕ) (d : ℝ) (i j : ℕ) :
    factor m d (m-i+j) = factor m d j + ((m-i : ℕ) : ℝ)/2 := by
  unfold factor c
  rw [Nat.cast_add]
  ring

theorem r_prod (hd : (m : ℝ) < 4*d) (hi : i ≤ m) :
    r m d i = (∏ j ∈ range i, factor m d j / factor m d (m-i+j)) / factor m d m := by
  have eq : pref m d m =
      pref m d (m-i) * ∏ j ∈ range i, factor m d (m-i+j) := by
    unfold pref
    rw [← prod_range_add, Nat.sub_add_cancel hi]
  rw [prod_div_distrib, r, pref_succ, eq, mul_comm (pref m d (m-i)), ← div_div]
  rw [mul_div_mul_right _ _ (pref_pos hd (m-i)).ne']
  rfl

theorem factor_mono (m : ℕ) (d : ℝ) : Monotone (factor m d) := by
  intro i j ij
  unfold factor c
  linarith only [Nat.cast_le (α:=ℝ) |>.mpr ij]

theorem r_decay (hd : (m : ℝ) < 4*d) (hi : i ≤ m) :
    r m d i ≤ Real.exp (-((i:ℝ) * ((m-i : ℕ) : ℝ) / (2 * factor m d m))) /
      factor m d m := by
  let δ : ℝ := ((m-i : ℕ) : ℝ)/2
  have near (j : ℕ) (hj : j ∈ range i) :
      factor m d j / factor m d (m-i+j) ≤ Real.exp (-(δ / factor m d m)) := by
    have le : m-i+j ≤ m := by have := mem_range.mp hj; omega
    have eq : factor m d j / factor m d (m-i+j) = 1 - δ / factor m d (m-i+j) := by
      rw [← div_self (factor_pos hd (m-i+j)).ne', ← sub_div]
      congr 1
      rw [factor_gap]
      exact (add_sub_cancel_right _ _).symm
    rw [eq]
    exact le_trans (sub_le_sub_left (div_le_div_of_nonneg_left
      (show 0 ≤ δ by unfold δ; positivity) (factor_pos hd _) (factor_mono m d le)) _)
      (Real.one_sub_le_exp_neg _)
  rw [r_prod hd hi]
  refine div_le_div_of_nonneg_right ?_ (factor_pos hd _).le
  have bound := prod_le_prod₀ (s:=range i)
    (fun j _ => (div_pos (factor_pos hd j) (factor_pos hd (m-i+j))).le) near
  rw [prod_const,card_range,← Real.exp_nat_mul] at bound
  refine bound.trans_eq ?_
  congr 1
  unfold δ
  ring

variable {b e : ℝ}

/-- The ratio of two adjusted factors can be controlled directly,
without differentiating or taking a logarithm. -/
theorem factor_compare (hb : 0 < b) (hd : b ≤ factor m d 0) (he : b ≤ factor m e 0)
    (i j : ℕ) :
    (factor m e j / factor m e (m-i+j)) / (factor m d j / factor m d (m-i+j)) ≤
      Real.exp (((m-i : ℕ) : ℝ)/2 * |e-d| / b^2) := by
  let δ : ℝ := ((m-i : ℕ) : ℝ)/2
  let den := factor m e (m-i+j) * factor m d j
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have dens : b^2 ≤ den := by
    rw [sq]
    exact mul_le_mul (he.trans (factor_mono m e (Nat.zero_le _)))
      (hd.trans (factor_mono m d (Nat.zero_le _))) hb.le
      (hb.le.trans (he.trans (factor_mono m e (Nat.zero_le _))))
  have dp : 0 < den := lt_of_lt_of_le (sq_pos_of_pos hb) dens
  have eq : factor m e j * factor m d (m-i+j) = δ * (e-d) + den := by
    unfold den δ
    rw [factor_gap, factor_gap]
    unfold factor
    ring
  rw [div_div_eq_mul_div, div_mul_eq_mul_div, div_div,eq]
  change (δ * (e-d) + den) / den ≤ _
  rw [add_div,div_self dp.ne']
  refine le_trans (add_le_add_left ?_ _) (Real.add_one_le_exp _)
  exact le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_abs_self _) hδ) dp.le)
    (div_le_div_of_nonneg_left (mul_nonneg hδ (abs_nonneg _)) (sq_pos_of_pos hb) dens)

theorem r_compare (hb : 0 < b) (hd : b ≤ factor m d 0) (he : b ≤ factor m e 0)
    (hi : i ≤ m) :
    r m e i ≤ Real.exp (|e-d| / b + (i : ℝ) * ((m-i : ℕ) : ℝ) * |e-d| / (2*b^2)) *
      r m d i := by
  have hd' : (m : ℝ) < 4*d := by
    unfold factor c at hd
    simp only [Nat.cast_zero] at hd
    linarith
  have he' : (m : ℝ) < 4*e := by
    unfold factor c at he
    simp only [Nat.cast_zero] at he
    linarith
  have last : factor m d m / factor m e m ≤ Real.exp (|e-d| / b) := by
    have eq : factor m d m = d-e+factor m e m := by unfold factor; ring
    rw [eq, add_div, div_self (factor_pos he' _).ne']
    refine le_trans (add_le_add_left ?_ _) (Real.add_one_le_exp _)
    apply le_trans (div_le_div_of_nonneg_right (le_abs_self _) (factor_pos he' m).le)
    rw [abs_sub_comm d e]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hb (he.trans (factor_mono m e (Nat.zero_le _)))
  have term := prod_le_prod₀ (s:=range i)
    (fun j _ => (div_pos (div_pos (factor_pos he' j) (factor_pos he' (m-i+j)))
      (div_pos (factor_pos hd' j) (factor_pos hd' (m-i+j)))).le)
    (fun j _ => factor_compare hb hd he i j)
  rw [prod_const,card_range,← Real.exp_nat_mul] at term
  rw [← div_le_iff₀ (r_pos hd' i), r_prod he' hi,r_prod hd' hi,div_div_eq_mul_div,
      mul_comm _ (factor m d m),← mul_div_assoc,div_div,← div_mul_div_comm,← prod_div_distrib]
  have eq : (i : ℝ) * (((m-i : ℕ) : ℝ)/2 * |e-d| / b^2) =
      (i : ℝ) * ((m-i : ℕ) : ℝ) * |e-d| / (2*b^2) := by ring
  rw [eq] at term
  rw [Real.exp_add]
  exact mul_le_mul_of_nonneg_right last (by
    apply prod_nonneg
    intro j _
    exact (div_pos (div_pos (factor_pos he' j) (factor_pos he' (m-i+j)))
      (div_pos (factor_pos hd' j) (factor_pos hd' (m-i+j)))).le) |>.trans
        (mul_le_mul_of_nonneg_left term (Real.exp_pos _).le)

#print axioms factor_compare
#print axioms r_compare
#print axioms factor_gap
#print axioms r_prod
#print axioms factor_mono
#print axioms r_decay
#print axioms factor_pos
#print axioms pref_pos
#print axioms pref_succ
#print axioms pref_mul_le
#print axioms r_pos
#print axioms r_symm
#print axioms r_end
#print axioms factor_reflect
#print axioms r_step
#print axioms r_le_end
#print axioms r_le
#print axioms vertical_start
#print axioms vertical_end
#print axioms vertical_bounds
#print axioms vertical_in
#print axioms balance
end
end Bands
