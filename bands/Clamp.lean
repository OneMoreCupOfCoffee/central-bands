import Leakage

/-!
The floor on the base current subtracts the same amount on both
sides. It costs one copy of the low-current set in a family estimate,
regardless of the number of auxiliary levels.
-/
namespace Bands
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {m : ℕ}

def clipD (D : V → ℝ) (R : ℝ) (x : V) := max (D x) (2*R)

omit [Fintype V] in
theorem clip_smooth {D : V → ℝ} {K : ℝ} {x y : V} (R : ℝ)
    (h : |D x - D y| ≤ K) : |clipD D R x - clipD D R y| ≤ K := by
  obtain ⟨a,b⟩ := abs_le.mp h
  unfold clipD
  rcases le_total (D x) (2*R) with hx|hx <;> rcases le_total (D y) (2*R) with hy|hy
  · rw [max_eq_right hx,max_eq_right hy,sub_self,abs_zero]; linarith
  · rw [max_eq_right hx,max_eq_left hy]; exact abs_le.mpr (by constructor <;> linarith)
  · rw [max_eq_left hx,max_eq_right hy]; exact abs_le.mpr (by constructor <;> linarith)
  rw [max_eq_left hx,max_eq_left hy]
  exact h

theorem clamp_balance (μ D d Y : V → ℝ) (g : V → V → ℝ)
    (hd : ∀ u, (m:ℝ) < 4*d u) (x : V) (i : Fin (m+1))
    (a : incoming g x = μ x * (D x + Y x/2))
    (b : outgoing g x = μ x * (D x - Y x/2)) :
    let f := lifted m μ d g
    let z := total m Y (x,i)
    let r₀ := r m (d x) i.val
    let loss := μ x*(d x-D x)*r₀
    incoming f (x,i) = μ x * (1+z*r₀/2) + change m d g x i - loss ∧
    outgoing f (x,i) = μ x * (1-z*r₀/2) - loss := by
  have h := balance (hd x) (show i.val ≤ m by omega) (Y x)
  have hin : incoming (lifted m μ d g) (x,i) =
      incoming (horiz m d g) (x,i) + incoming (vert m μ d) (x,i) := by
    simp only [incoming,lifted,sum_add_distrib]
  have hout : outgoing (lifted m μ d g) (x,i) =
      outgoing (horiz m d g) (x,i) + outgoing (vert m μ d) (x,i) := by
    simp only [outgoing,lifted,sum_add_distrib]
  have err : change m d g x i = incoming (horiz m d g) (x,i) - incoming g x * r m (d x) i.val := by
    rw [h_in]
    simp only [change,incoming,mul_sub,sum_sub_distrib,sum_mul]
  dsimp only [total]
  rw [hin,hout,v_in,v_out m μ d hd,h_out,err,a,b,← h.1,← h.2]
  constructor <;> ring

theorem net_decay (f : V → V → ℝ) (z : V → ℝ) (x : V)
    {p b r₀ k a : ℝ} (hp : 0 ≤ p) (hb : 1 ≤ b) (hr : 0 ≤ r₀)
    (net : |incoming f x - outgoing f x - p*z x*r₀| ≤ p*b*r₀)
    (ha : 0 ≤ a) (hk : 0 < k) (decay : r₀ ≤ a*Real.exp (-k*b)) :
    defect f z x ≤ p*((4/k)*a*Real.exp (-k*|z x|/2)) := by
  have h : 0 ≤ b := by linarith
  have nn : 0 ≤ p*r₀ := mul_nonneg hp hr
  obtain ⟨lo,hi⟩ := abs_le.mp net
  by_cases pos : 0 < defect f z x
  · have loc : |z x| ≤ b := by
      unfold defect at pos
      split at pos
      · rename_i low
        have g := (lt_max_iff.mp pos).resolve_right (lt_irrefl _)
        refine abs_le.mpr ⟨?_,by linarith⟩
        by_contra! bad
        linarith only [hi,g,mul_nonneg (sub_nonneg.mpr bad.le) nn]
      rename_i high
      have g := (lt_max_iff.mp pos).resolve_right (lt_irrefl _)
      refine abs_le.mpr ⟨by linarith,?_⟩
      by_contra! bad
      linarith only [lo,g,mul_nonneg (sub_nonneg.mpr bad.le) nn]
    have le : defect f z x ≤ p*(2*b*r₀) := by
      obtain ⟨l,u⟩ := abs_le.mp loc
      unfold defect
      split
      · exact max_le (by linarith only [hi,mul_nonneg (sub_nonneg.mpr u) nn]) (by positivity)
      exact max_le (by linarith only [lo,mul_nonneg (sub_nonneg.mpr l) nn]) (by positivity)
    refine le.trans (mul_le_mul_of_nonneg_left ?_ hp)
    exact le_trans (mul_le_mul_of_nonneg_left decay (by positivity)) (absorb ha hk loc)
  exact (le_of_not_gt pos).trans (by positivity)

#print axioms clip_smooth
#print axioms clamp_balance
#print axioms net_decay
end
end Bands
