import Question
import Counting

open Finset
open scoped Classical

theorem Review.certified : Review.question := by
  intro L hL
  refine ⟨Bands.cutoff L, Bands.cutoff_pos hL, ?_⟩
  intro n big X ord fin live p mass low
  have lp : 0 < L := by linarith
  have pos (i : Fin n) (x : X i) : 0 < p i x :=
    lt_of_lt_of_le (one_div_pos.mpr lp) (low i x)
  have atoms (i : Fin n) (x : X i) : 1 ≤ L*p i x :=
    (div_le_iff₀' lp).mp (low i x)
  have act : Bands.activeCount X = n := (Bands.active_all X live).trans (Fintype.card_fin n)
  refine ⟨fun i => Bands.score (p i) (pos i), fun i =>
    ⟨Bands.score_rise _ _, Bands.score_zero _ _, Bands.variance_fit _ _⟩,?_⟩
  intro h hh b
  have lim : Bands.cutoff L ≤ (Bands.activeCount X : ℝ) := by rw [act]; exact big
  obtain ⟨ok,bound⟩ := Bands.weighted_central L hL p pos mass atoms lim h hh
  have eq : Bands.center p pos h = b := by
    unfold Bands.center b
    ext x
    simp only [mem_filter,mem_univ,true_and,Bands.window,zero_sub,zero_add,neg_div]
  rw [eq] at ok bound
  rw [act] at bound
  exact ⟨(Bands.isH_iff _ _).mpr ok,fun s hs => bound s ((Bands.isH_iff _ _).mp hs)⟩

#print axioms Review.certified
