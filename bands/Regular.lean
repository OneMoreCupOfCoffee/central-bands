import Clamp
import Tiling

/-!
Conditions on a single finite weighted order. The scale R and the
oscillation bound K are fixed before the height of the family.
-/
namespace Bands
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [PartialOrder V] [Fintype V]

structure Regular (p D Y : V → ℝ) (g : V → V → ℝ) (R K : ℝ) : Prop where
  hR : 1 ≤ R
  hK : 2 ≤ K
  pos : ∀ x, 0 < p x
  mass : (∑ x, p x) = 1
  rise : ∀ x y, x < y → Y x + 1 ≤ Y y
  nn : ∀ x y, 0 ≤ g x y
  up : ∀ x y, g x y ≠ 0 → x < y
  jump : ∀ x y, g x y ≠ 0 → Y y = Y x + 1
  osc : ∀ x y, g x y ≠ 0 → |D x - D y| ≤ K
  hin : ∀ x, incoming g x = p x * (D x + Y x/2)
  hout : ∀ x, outgoing g x = p x * (D x - Y x/2)
  bound : ∀ x, D x ≤ K*R
  rare : (∑ x, step (D x < 2*R) * p x) ≤ K^2/R^2

variable {p D Y : V → ℝ} {g : V → V → ℝ} {R K : ℝ}
namespace Regular

theorem magnitude (q : Regular p D Y g R K) (x : V) : |Y x| ≤ 2*D x := by
  have ina : 0 ≤ incoming g x := sum_nonneg fun i _ => q.nn i x
  have outa : 0 ≤ outgoing g x := sum_nonneg fun i _ => q.nn x i
  rw [q.hin] at ina
  rw [q.hout] at outa
  have l := nonneg_of_mul_nonneg_right ina (q.pos x)
  have u := nonneg_of_mul_nonneg_right outa (q.pos x)
  exact abs_le.mpr (by constructor <;> linarith)

theorem cap (q : Regular p D Y g R K) (x : V) :
    incoming g x ≤ p x * (2*K*R) := by
  rw [q.hin]
  apply mul_le_mul_of_nonneg_left _ (q.pos x).le
  linarith [(abs_le.mp (q.magnitude x)).2,q.bound x]

theorem second_moment (q : Regular p D Y g R K) :
    ∑ x, p x * Y x ^ 2 = ∑ x, p x * D x := by
  have var : ∑ x, Y x * (incoming g x - outgoing g x) = ∑ x, outgoing g x := by
    rw [gain g Y]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    by_cases h : g x y = 0
    · simp [h]
    rw [q.jump x y h]
    ring
  have eq : (∑ x, incoming g x) = ∑ x, outgoing g x := by
    unfold incoming outgoing
    exact sum_comm
  calc
    _ = ∑ x, Y x * (incoming g x - outgoing g x) := by
      apply sum_congr rfl
      intro x _
      rw [q.hin,q.hout]
      ring
    _ = ∑ x, (incoming g x + outgoing g x) / 2 := by
      simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib,eq,var]
      ring
    _ = _ := by
      apply sum_congr rfl
      intro x _
      rw [q.hin,q.hout]
      ring

theorem moment_cap (q : Regular p D Y g R K) :
    ∑ x, p x * Y x ^ 2 ≤ K*R := by
  rw [q.second_moment]
  calc
    _ ≤ ∑ x, p x * (K*R) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (q.bound x) (q.pos x).le
    _ = _ := by rw [← sum_mul,q.mass,one_mul]

theorem large_height (q : Regular p D Y g R K) {m : ℕ} (big : R ≤ (m:ℝ)) :
    1 ≤ (∑ x, step (window 0 (m+1) (Y x)) * p x) + 4*K/R := by
  have hr : 0 < R := by linarith [q.hR]
  have point (x : V) : p x ≤ step (window 0 (m+1) (Y x)) * p x + (4/R^2)*(p x*Y x^2) := by
    have hx := q.pos x
    by_cases w : window 0 (m+1) (Y x)
    · rw [step,ite_eq_left w,one_mul]; exact le_add_of_nonneg_right (by positivity)
    rw [step,ite_eq_right w,zero_mul,zero_add]
    unfold window at w
    rw [Nat.cast_add,Nat.cast_one] at w
    have sq : R^2 ≤ 4*(Y x)^2 := by
      by_cases h : 0 - ((m:ℝ)+1)/2 ≤ Y x
      · have e : R ≤ 2*Y x := by linarith [le_of_not_gt (fun z => w ⟨h,z⟩)]
        nlinarith [mul_nonneg (sub_nonneg.mpr e) (show 0 ≤ 2*Y x + R by linarith)]
      have e : R ≤ -(2*Y x) := by linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr e) (show 0 ≤ -(2*Y x) + R by linarith)]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left sq hx.le]
  have t := sum_le_sum (s := univ) fun x _ => point x
  rw [q.mass,sum_add_distrib,← mul_sum] at t
  apply t.trans
  apply add_le_add le_rfl
  exact (mul_le_mul_of_nonneg_left q.moment_cap (by positivity : 0 ≤ 4/R^2)).trans
    (le_of_eq (by field_simp))

#print axioms magnitude
#print axioms cap
#print axioms second_moment
#print axioms moment_cap
#print axioms large_height
end Regular
end
end Bands
