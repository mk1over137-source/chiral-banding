-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.Cylinder

@[expose] public section

/-! A product running through the first piece of a double mapping cylinder. -/

noncomputable section

namespace Chiral.Column

open Topology DoubleCyl
open scoped unitInterval

variable {Q L E W C : Type} [TopologicalSpace Q] [TopologicalSpace L] [TopologicalSpace E]
  [TopologicalSpace W] [TopologicalSpace C] (f : C(Fin 2 × L, W)) (g : C(Fin 2 × L, C))
  (i : Fin 2 → C(Q, L)) (k : C(Q × I, W))

def clip (t : ℝ) : I := Set.projIcc 0 1 zero_le_one t

theorem clip_cont : Continuous clip := continuous_projIcc (h := zero_le_one)

theorem clip_val {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : (clip t : ℝ) = t := by
  rw [clip, Set.projIcc_of_mem _ ⟨h0, h1⟩]

theorem clip_zero {t : ℝ} (h : t ≤ 0) : clip t = 0 := Set.projIcc_of_le_left _ h
theorem clip_one {t : ℝ} (h : 1 ≤ t) : clip t = 1 := Set.projIcc_of_right_le _ h

/-- Collar, first piece, collar. -/
def col (z : Q × ℝ) : D f g :=
  if z.2 ≤ 0 then mid f g ((0, i 0 z.1), clip (-z.2))
  else if z.2 ≤ 1 then left f g (k (z.1, clip z.2)) else mid f g ((1, i 1 z.1), clip (z.2 - 1))

variable {f g i k}

theorem col_low {q : Q} {t : ℝ} (h : t ≤ 0) : col f g i k (q, t) = mid f g ((0, i 0 q), clip (-t)) :=
  ite_eq_left h

variable (h0 : ∀ q, k (q, 0) = f (0, i 0 q)) (h1 : ∀ q, k (q, 1) = f (1, i 1 q))

include h0 in
theorem col_mid {q : Q} {t : ℝ} (h : 0 ≤ t) (h' : t ≤ 1) :
    col f g i k (q, t) = left f g (k (q, clip t)) := by
  rcases h.eq_or_lt with rfl | l
  · rw [col_low le_rfl, neg_zero, clip_zero le_rfl, mid_zero, h0]
  · rw [col, ite_eq_right (not_le.2 l), ite_eq_left h']

include h1 in
theorem col_high {q : Q} {t : ℝ} (h : 1 ≤ t) :
    col f g i k (q, t) = mid f g ((1, i 1 q), clip (t - 1)) := by
  rcases h.eq_or_lt with rfl | l
  · rw [col, ite_eq_right (by norm_num), ite_eq_left le_rfl, clip_one le_rfl, h1, sub_self, clip_zero le_rfl,
      mid_zero]
  · rw [col, ite_eq_right (by simp only; linarith), ite_eq_right (not_le.2 l)]

include h0 h1 in
theorem col_cont : Continuous (col f g i k) := by
  have mc := mid_cont f g
  have cc := clip_cont
  refine Continuous.if_le ?_ (Continuous.if_le ?_ ?_ continuous_snd continuous_const ?_)
    continuous_snd continuous_const ?_
  · exact mc.comp (by fun_prop)
  · exact (left_cont f g).comp (by fun_prop)
  · exact mc.comp (by fun_prop)
  · rintro ⟨q, t⟩ rfl
    simp only
    rw [clip_one le_rfl, h1, sub_self, clip_zero le_rfl, mid_zero]
  · rintro ⟨q, t⟩ rfl
    simp only
    rw [ite_eq_left zero_le_one, neg_zero, clip_zero le_rfl, mid_zero, h0]

theorem mid_in {l : Fin 2 × L} {t : ℝ} (a : 0 < t) (b : t < 1) :
    mid f g (l, clip t) = center f g l ⟨⟨t, a.le, b.le⟩, a, b⟩ := by
  rw [← mid_center]
  congr 2
  exact Subtype.ext (clip_val a.le b.le)

include h0 h1 in
/-- The product is embedded away from its ends. -/
theorem col_inj (k1 : Function.Injective k) (i1 : ∀ j, Function.Injective (i j)) {q q' : Q} {t t' : ℝ}
    (a : -1 < t) (b : t < 2) (a' : -1 < t') (b' : t' < 2)
    (e : col f g i k (q, t) = col f g i k (q', t')) : q = q' ∧ t = t' := by
  have low {q : Q} {t : ℝ} (a : -1 < t) (l : t < 0) : col f g i k (q, t) =
      center f g (0, i 0 q) ⟨⟨-t, by linarith, by linarith⟩, by
        constructor <;> refine Subtype.mk_lt_mk.2 ?_ <;> linarith⟩ := by
    rw [col_low l.le, mid_in (by linarith) (by linarith)]
  have high {q : Q} {t : ℝ} (l : 1 < t) (b : t < 2) : col f g i k (q, t) =
      center f g (1, i 1 q) ⟨⟨t - 1, by linarith, by linarith⟩, by
        constructor <;> refine Subtype.mk_lt_mk.2 ?_ <;> linarith⟩ := by
    rw [col_high h1 l.le, mid_in (by linarith) (by linarith)]
  rcases lt_or_ge t 0 with l | l
  · rw [low a l] at e
    rcases lt_or_ge t' 0 with l' | l'
    · rw [low a' l'] at e
      have := Sum.inr.inj (Sum.inr.inj e)
      obtain ⟨u, v⟩ := Prod.mk.inj this
      have w := congrArg (fun x : J ↦ ((x : I) : ℝ)) v
      exact ⟨i1 0 (Prod.mk.inj u).2, by simpa using w⟩
    rcases le_or_gt t' 1 with m' | m'
    · rw [col_mid h0 l' m'] at e
      exact absurd e (by simp [center, left])
    · rw [high m' b'] at e
      have := (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj e))).1).1
      exact absurd this (by decide)
  rcases le_or_gt t 1 with m | m
  · rw [col_mid h0 l m] at e
    rcases lt_or_ge t' 0 with l' | l'
    · rw [low a' l'] at e
      exact absurd e (by simp [center, left])
    rcases le_or_gt t' 1 with m' | m'
    · rw [col_mid h0 l' m'] at e
      obtain ⟨u, v⟩ := Prod.mk.inj (k1 (Sum.inl.inj e))
      exact ⟨u, by rw [← clip_val l m, v, clip_val l' m']⟩
    · rw [high m' b'] at e
      exact absurd e (by simp [center, left])
  · rw [high m b] at e
    rcases lt_or_ge t' 0 with l' | l'
    · rw [low a' l'] at e
      have := (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj e))).1).1
      exact absurd this (by decide)
    rcases le_or_gt t' 1 with m' | m'
    · rw [col_mid h0 l' m'] at e
      exact absurd e (by simp [center, left])
    · rw [high m' b'] at e
      obtain ⟨u, v⟩ := Prod.mk.inj (Sum.inr.inj (Sum.inr.inj e))
      have w := congrArg (fun x : J ↦ ((x : I) : ℝ)) v
      exact ⟨i1 1 (Prod.mk.inj u).2, by simpa using w⟩

end Chiral.Column
