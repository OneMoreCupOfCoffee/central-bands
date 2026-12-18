import Crossing
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.LocallyConvex.Separation

/-!
Tight flow for a weighted least-square score on a finite partial order.
A feasible direction needs to be monotone only on tight inequalities.
The product of the total squared score and the edge displacement absorbs
the prescribed mass in the separating hyperplane argument.
-/
namespace Bands
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [PartialOrder V]

/-- A common positive step works for every comparable pair. -/
theorem feasible_direction (Y h : V → ℝ) (rise : ∀ x y, x < y → Y x + 1 ≤ Y y)
    (mono : ∀ x y, x < y → Y y = Y x + 1 → h x ≤ h y)
    (s : Finset (V × V)) :
    ∃ u : ℝ, 0 < u ∧ ∀ t : ℝ, 0 < t → t ≤ u → ∀ e ∈ s, e.1 < e.2 →
      Y e.1 + t*h e.1 + 1 ≤ Y e.2 + t*h e.2 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert e s _ ih =>
    obtain ⟨u,up,good⟩ := ih
    have piece : ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, 0 < t → t ≤ a → e.1 < e.2 →
        Y e.1 + t*h e.1 + 1 ≤ Y e.2 + t*h e.2 := by
      by_cases lt : e.1 < e.2
      · have step := rise _ _ lt
        by_cases le : h e.1 ≤ h e.2
        · refine ⟨1,zero_lt_one,fun t ht _ _ => ?_⟩
          linarith only [step,mul_le_mul_of_nonneg_left le ht.le]
        have slack : 0 < Y e.2 - (Y e.1+1) :=
          sub_pos.mpr (lt_of_le_of_ne step fun eq => le (mono _ _ lt eq.symm))
        have gap : 0 < h e.1 - h e.2 := sub_pos.mpr (lt_of_not_ge le)
        refine ⟨_,div_pos slack gap,fun t _ bound _ => ?_⟩
        linarith only [(le_div_iff₀ gap).mp bound]
      exact ⟨1,zero_lt_one,fun _ _ _ lt' => (lt lt').elim⟩
    obtain ⟨a,ap,valid⟩ := piece
    refine ⟨min a u,lt_min ap up,fun t ht b z hz => ?_⟩
    rcases mem_insert.mp hz with rfl|mem
    · exact valid t ht (le_min_iff.mp b).1
    exact good t ht (le_min_iff.mp b).2 z mem

variable [Fintype V]

theorem optimal_test (p Y : V → ℝ) (hp : ∀ x, 0 < p x)
    (rise : ∀ x y, x < y → Y x + 1 ≤ Y y)
    (opt : ∀ Z : V → ℝ, (∀ x y, x < y → Z x + 1 ≤ Z y) →
       (∑ x, p x * Y x ^ 2) ≤ ∑ x, p x * Z x ^ 2)
    (h : V → ℝ) (mono : ∀ x y, x < y → Y y = Y x + 1 → h x ≤ h y) :
    (∑ x, h x * (-(p x * Y x))) ≤ 0 := by
  by_contra! pos
  obtain ⟨u,up,safe⟩ := feasible_direction Y h rise mono univ
  let a := ∑ x, h x * (-(p x * Y x))
  let b := ∑ x, p x * h x ^ 2
  have nn : 0 ≤ b := sum_nonneg fun x _ => mul_nonneg (hp x).le (sq_nonneg _)
  have bp := add_pos_of_nonneg_of_pos nn zero_lt_one
  let t := min u (a/(b+1))
  have tp : 0 < t := lt_min up (div_pos pos bp)
  have tb : t*(b+1) ≤ a := (le_div_iff₀ bp).mp (min_le_right _ _)
  have first : t*b < 2*a := by
    change 0 < a at pos
    linarith only [pos,tb,tp]
  have lower := opt (fun x => Y x + t*h x)
    (fun x y lt => safe t tp (min_le_left _ _) (x,y) (mem_univ _) lt)
  have diff : (∑ x, p x * (Y x + t*h x)^2) =
      (∑ x, p x * Y x ^ 2) - 2*t*a + t^2*b := by
    unfold a b
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [diff] at lower
  linarith only [lower,mul_lt_mul_of_pos_left first tp]

private def unitAt (y x : V) : ℝ := if y = x then 1 else 0

private def arrow (Y : V → ℝ) (S : ℝ) (u : V × V) : V → ℝ :=
  if u.1 < u.2 ∧ Y u.2 = Y u.1 + 1 then S • (unitAt u.1 - unitAt u.2) else 0

private theorem tight_hull (p Y : V → ℝ) (S : ℝ)
    (eq : S = ∑ x, p x * Y x ^ 2) (pos : 0 < S)
    (test : ∀ h : V → ℝ, (∀ x y, x < y → Y y = Y x + 1 → h x ≤ h y) →
      (∑ x, h x * (-(p x * Y x))) ≤ 0) :
    (fun x => -(p x * Y x)) ∈ convexHull ℝ (Set.range (arrow Y S)) := by
  let d := fun x => -(p x * Y x)
  by_contra fail
  obtain ⟨f,t,hf,hd⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) ((Set.finite_range (arrow Y S)).isClosed_convexHull ℝ) fail
  have expand : (∑ x, d x • unitAt x) = d := by
    funext z
    simp [unitAt, Finset.sum_apply]
  have pairing : (∑ x, f (unitAt x) * d x) = f d := by
    conv => rhs; rw [← expand,map_sum]
    exact sum_congr rfl fun x _ => by rw [map_smul, smul_eq_mul, mul_comm]
  let h := fun x => S * f (unitAt x) + t * Y x
  have mono (x y : V) (lt : x < y) (step : Y y = Y x + 1) : h x ≤ h y := by
    have bound := hf _ (subset_convexHull ℝ _ (Set.mem_range_self (f:=arrow Y S) (x,y)))
    simp only [arrow, lt, step, and_self, ite_true, map_smul, smul_eq_mul, map_sub] at bound
    unfold h
    rw [step]
    linarith only [bound]
  have value : (∑ x, h x * d x) = S * (f d - t) := by
    have moment : (∑ x, Y x * d x) = -S := by
      rw [eq, ← sum_neg_distrib]
      exact sum_congr rfl fun x _ => by unfold d; ring
    simp only [h, add_mul, mul_assoc, sum_add_distrib, ← mul_sum, pairing, moment]
    ring
  exact (mul_pos pos (sub_pos.mpr hd)).not_ge (value.symm.trans_le (test h mono))

/-- The minimizer supports a nonnegative flow on unit-rise comparisons.
The signs in the divergence correspond to an upward orientation. -/
theorem optimal_flow (p Y : V → ℝ) (hp : ∀ x, 0 < p x)
    (rise : ∀ x y, x < y → Y x + 1 ≤ Y y)
    (opt : ∀ Z : V → ℝ, (∀ x y, x < y → Z x + 1 ≤ Z y) →
       (∑ x, p x * Y x ^ 2) ≤ ∑ x, p x * Z x ^ 2) :
    ∃ g : V → V → ℝ, (∀ x y, 0 ≤ g x y) ∧
      (∀ x y, g x y ≠ 0 → x < y) ∧
      (∀ x y, g x y ≠ 0 → Y y = Y x + 1) ∧
      ∀ x, incoming g x - outgoing g x = p x * Y x := by
  let S := ∑ x, p x * Y x ^ 2
  have nn (x : V) : 0 ≤ p x * Y x ^ 2 := mul_nonneg (hp x).le (sq_nonneg _)
  have sn : 0 ≤ S := sum_nonneg fun x _ => nn x
  rcases sn.eq_or_lt with eq|pos
  · refine ⟨fun _ _ => 0,fun _ _ => le_rfl,by simp,by simp,fun x => ?_⟩
    have le : p x * Y x ^ 2 ≤ S := single_le_sum (f:=fun y => p y * Y y ^ 2)
      (fun y _ => nn y) (mem_univ x)
    have yz : Y x = 0 := by
      by_contra hy
      exact (mul_pos (hp x) (sq_pos_of_ne_zero hy)).not_ge (le.trans_eq eq.symm)
    simp [incoming,outgoing,yz]
  have hull := tight_hull p Y S rfl pos (optimal_test p Y hp rise opt)
  rw [convexHull_range_eq_exists_affineCombination] at hull
  obtain ⟨s,w,hw,hs,h⟩ := hull
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hs] at h
  let a := fun e => if e ∈ s then w e else 0
  have an (e) : 0 ≤ a e := by
    unfold a
    split
    · exact hw _ ‹_›
    exact le_rfl
  have point (x) : -(p x * Y x) = ∑ e, a e * arrow Y S e x := by
    change (fun z => -(p z * Y z)) x = _
    rw [← h, Finset.sum_apply]
    simp [a,ite_mul]
  let g := fun x y => if x < y ∧ Y y = Y x + 1 then a (x,y) * S else 0
  have support (x y) (ne : g x y ≠ 0) : x < y ∧ Y y = Y x + 1 := by
    by_contra wrong
    exact ne (ite_eq_right wrong)
  refine ⟨g,?_,fun x y ne => (support x y ne).1,fun x y ne => (support x y ne).2,?_⟩
  · intro x y
    unfold g
    split
    · exact mul_nonneg (an _) pos.le
    exact le_rfl
  intro x
  have edge (e : V × V) :
      a e * arrow Y S e x = g e.1 e.2 * (unitAt e.1 x - unitAt e.2 x) := by
    by_cases good : e.1 < e.2 ∧ Y e.2 = Y e.1 + 1
    · simp only [arrow,g,ite_eq_left good,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,mul_assoc]
    · simp only [arrow,g,ite_eq_right good,Pi.zero_apply,mul_zero,zero_mul]
  have net : -(p x * Y x) = outgoing g x - incoming g x := by
    rw [point,Fintype.sum_prod_type]
    simp [edge, unitAt, mul_sub, sum_sub_distrib, outgoing, incoming]
  linarith only [net]

#print axioms optimal_flow
#print axioms feasible_direction
#print axioms optimal_test
end
end Bands
