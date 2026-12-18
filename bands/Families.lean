import Crossing
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Lattice.Fold

/-!
An h-family is tested against every chain it contains.
The lift uses h levels, indexed from zero to h-1.
-/
namespace Bands
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [PartialOrder V] {m : ℕ}

def chain (a : Finset V) : Prop :=
  ∀ x ∈ a, ∀ y ∈ a, x ≤ y ∨ y ≤ x

def family (s : Finset V) (h : ℕ) : Prop :=
  ∀ a ⊆ s, chain a → a.card ≤ h

def below (s : Finset V) (x : V) :=
  s.powerset.filter fun a => chain a ∧ ∀ z ∈ a, z < x

def depth (s : Finset V) (x : V) : ℕ := (below s x).sup card

theorem depth_attained (s : Finset V) (x : V) :
    ∃ a ⊆ s, chain a ∧ (∀ z ∈ a, z < x) ∧ a.card = depth s x := by
  have ne : (below s x).Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [chain]⟩⟩
  obtain ⟨a,ha,e⟩ := exists_mem_eq_sup (below s x) ne card
  obtain ⟨sub,c,b⟩ := mem_filter.mp ha
  exact ⟨a,mem_powerset.mp sub,c,b,e.symm⟩

theorem extend_depth (s : Finset V) {x : V} (xs : x ∈ s) :
    ∃ a ⊆ s, chain a ∧ (∀ z ∈ a, z ≤ x) ∧ a.card = depth s x + 1 := by
  obtain ⟨a,sub,c,b,e⟩ := depth_attained s x
  have out : x ∉ a := fun hx => lt_irrefl _ (b _ hx)
  refine ⟨insert x a,insert_subset xs sub,?_,?_,by rw [card_insert_of_notMem out,e]⟩
  · intro u hu v hv
    rcases mem_insert.mp hu with eq|hu'
    · subst u
      rcases mem_insert.mp hv with eq|hv'
      · exact Or.inl eq.ge
      · exact Or.inr (b _ hv').le
    rcases mem_insert.mp hv with eq|hv'
    · subst v
      exact Or.inl (b _ hu').le
    exact c u hu' v hv'
  intro z hz
  rcases mem_insert.mp hz with rfl|hz
  · exact le_rfl
  exact (b z hz).le

theorem lift_levels (s : Finset V) (hs : family s (m+1)) :
    ∃ k : V → Fin (m+1), ∀ x ∈ s, ∀ y ∈ s, x < y → k y < k x := by
  have bound (x : V) (xs : x ∈ s) : depth s x ≤ m := by
    obtain ⟨a,sub,c,_,e⟩ := extend_depth s xs
    have h := hs a sub c
    omega
  refine ⟨fun x => ⟨m - depth s x, by omega⟩,?_⟩
  intro x xs y ys xy
  obtain ⟨a,sub,c,b,e⟩ := extend_depth s xs
  have ha : a ∈ below s y := mem_filter.mpr ⟨mem_powerset.mpr sub,c,
    fun z hz => lt_of_le_of_lt (b z hz) xy⟩
  have le : a.card ≤ depth s y := le_sup (f := card) ha
  have := bound y ys
  change m - depth s y < m - depth s x
  omega

theorem levels_family (s : Finset V) (k : V → Fin (m+1))
    (rev : ∀ x ∈ s, ∀ y ∈ s, x < y → k y < k x) : family s (m+1) := by
  intro a sub c
  have inj : Set.InjOn k (a : Set V) := by
    intro x hx y hy eq
    by_contra ne
    rcases c x hx y hy with h|h
    · exact (rev x (sub hx) y (sub hy) (lt_of_le_of_ne h ne)).ne eq.symm
    · exact (rev y (sub hy) x (sub hx) (lt_of_le_of_ne h (Ne.symm ne))).ne eq
  rw [← card_image_of_injOn inj]
  simpa using card_le_univ (a.image k)

theorem lift_iff (s : Finset V) :
    family s (m+1) ↔ ∃ k : V → Fin (m+1), ∀ x ∈ s, ∀ y ∈ s, x < y → k y < k x :=
  ⟨lift_levels s,fun ⟨k,h⟩ => levels_family s k h⟩

theorem weight_lift (s : Finset V) (hs : family s (m+1)) (p : V → ℝ) :
    ∃ t : Finset (V × Fin (m+1)), (∀ x ∈ t, ∀ y ∈ t, ¬ x < y) ∧
      ∑ u ∈ t, p u.1 = ∑ x ∈ s, p x := by
  obtain ⟨k,rev⟩ := lift_levels s hs
  let g := fun x => (x,k x)
  refine ⟨s.image g,?_,?_⟩
  · intro u hu v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    intro lt
    have ne : x ≠ y := by
      intro eq
      subst y
      exact lt_irrefl _ lt
    exact (rev x hx y hy (lt_of_le_of_ne lt.le.1 ne)).not_ge lt.le.2
  rw [sum_image]
  intro x _ y _ e
  exact congrArg Prod.fst e

variable [Fintype V]

theorem family_bound (s : Finset V) (hs : family s (m+1)) (p : V → ℝ)
    (f : V × Fin (m+1) → V × Fin (m+1) → ℝ) (z : V × Fin (m+1) → ℝ)
    (nn : ∀ x y, 0 ≤ f x y) (up : ∀ x y, f x y ≠ 0 → x < y)
    (jump : ∀ x y, f x y ≠ 0 → z y = z x + 1) :
    ∑ x ∈ s, p x ≤
      (∑ x, step (middle z x) * outgoing f x) + (∑ x, defect f z x) +
      ∑ x, max (p x.1 - max (incoming f x) (outgoing f x)) 0 := by
  obtain ⟨t,ind,eq⟩ := weight_lift s hs p
  rw [← eq]
  exact comparison f t z ind nn up jump (fun x => p x.1)

#print axioms depth_attained
#print axioms extend_depth
#print axioms lift_iff
#print axioms weight_lift
#print axioms family_bound
end
end Bands
