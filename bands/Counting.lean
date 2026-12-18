import CentralBands

/-!
Direct counting-measure formulation. The test quantifies over all
ambient chains and counts the members of the family they contain.
-/
namespace Bands
open Finset
open scoped Classical
noncomputable section

def isH {V : Type} [PartialOrder V] (s : Finset V) (h : ℕ) :=
  ∀ t : Finset V, (∀ x ∈ t, ∀ y ∈ t, x ≤ y ∨ y ≤ x) → (t ∩ s).card ≤ h

theorem isH_iff {V : Type} [PartialOrder V] (s : Finset V) (h : ℕ) :
    isH s h ↔ family s h := by
  constructor
  · intro ok t sub c
    have le := ok t c
    rwa [inter_eq_left.mpr sub] at le
  intro ok t c
  refine ok _ inter_subset_right ?_
  exact fun x hx y hy => c x (mem_inter.mp hx).1 y (mem_inter.mp hy).1

variable {ι : Type} [Fintype ι] (X : ι → Type) [∀ i, Fintype (X i)] [∀ i, PartialOrder (X i)]

def flat (i : ι) (_ : X i) := 1 / (Fintype.card (X i) : ℝ)

theorem active_all (live : ∀ i, ∃ x y : X i, x < y) :
    activeCount X = Fintype.card ι := by
  unfold activeCount
  have eq : univ.filter (fun i => ∃ x y : X i, x < y) = (univ : Finset ι) :=
    filter_true_of_mem fun i _ => live i
  rw [eq,card_univ]

omit [Fintype ι] in
theorem flat_pos (_live : ∀ i, ∃ x y : X i, x < y) (i : ι) (x : X i) : 0 < flat X i x := by
  have e : 0 < Fintype.card (X i) := Fintype.card_pos_iff.mpr ⟨x⟩
  unfold flat
  positivity

omit [Fintype ι] in
theorem flat_mass (live : ∀ i, ∃ x y : X i, x < y) (i : ι) :
    (∑ x, flat X i x) = 1 := by
  obtain ⟨x,_,_⟩ := live i
  have e : 0 < Fintype.card (X i) := Fintype.card_pos_iff.mpr ⟨x⟩
  simp only [flat,sum_const,card_univ,nsmul_eq_mul]
  field_simp

omit [∀ i, PartialOrder (X i)] in
theorem flat_sum (s : Finset (∀ i, X i)) :
    (∑ x ∈ s, ∏ i, flat X i (x i)) =
      (s.card:ℝ) * (∏ i, 1 / (Fintype.card (X i) : ℝ)) := by
  simp only [flat,sum_const,nsmul_eq_mul]

/-- For every product of n non-antichains of size at most L, once n
exceeds a threshold depending only on L, the displayed set is an
h-family and bounds every h-family to a relative factor 1+C(L)/n. -/
theorem counting (L : ℝ) (hl : 1 ≤ L) (size : ∀ i, (Fintype.card (X i) : ℝ) ≤ L)
    (live : ∀ i, ∃ x y : X i, x < y) (big : cutoff L ≤ (Fintype.card ι : ℝ))
    (h : ℕ) (hh : 0 < h) :
    let b := center (flat X) (flat_pos X live) h
    isH b h ∧ ∀ s : Finset (∀ i, X i), isH s h →
      (s.card : ℝ) ≤ (1+cutoff L/(Fintype.card ι : ℝ)) * b.card := by
  have atoms (i : ι) (x : X i) : 1 ≤ L * flat X i x := by
    have e : 0 < (Fintype.card (X i) : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
    rw [flat,← mul_div_assoc,mul_one,le_div_iff₀ e,one_mul]
    exact size i
  have large : cutoff L ≤ (activeCount X : ℝ) := by rw [active_all X live]; exact big
  obtain ⟨ok,top⟩ := weighted_central L hl (flat X) (flat_pos X live)
    (flat_mass X live) atoms large h hh
  refine ⟨(isH_iff _ _).mpr ok,?_⟩
  intro s hs
  have u := top s ((isH_iff _ _).mp hs)
  rw [active_all X live,flat_sum,flat_sum,← mul_assoc] at u
  apply le_of_mul_le_mul_right u
  apply prod_pos
  intro i _
  obtain ⟨x,_,_⟩ := live i
  exact flat_pos X live i x

#print axioms isH_iff
#print axioms active_all
#print axioms flat_pos
#print axioms flat_mass
#print axioms flat_sum
#print axioms counting
end
end Bands
