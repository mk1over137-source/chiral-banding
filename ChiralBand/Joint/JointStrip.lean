-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.CylinderHaus

@[expose] public section

/-! The two collars and the whole intervening cylinder form a single open product. -/
noncomputable section
namespace Chiral.Joint
open Topology Set DoubleCyl
open scoped unitInterval

variable {L W A : Type} [TopologicalSpace L] [TopologicalSpace W] [TopologicalSpace A]
  {f : C(L,W)} {g : C(L,A)}

/-- A parametrized collar, including its closed outer slice. -/
structure Sleeve (f : C(L,W)) where
  map : C(L × I,W)
  injective : Function.Injective map
  zero : ∀ l, map (l,0) = f l
  opened : IsOpen {w | ∃ l t, t ≠ 1 ∧ map (l,t) = w}

variable (c : Sleeve f) (d : Sleeve g)

def strip (x : L × ℝ) : D f g :=
  if x.2 ≤ 0 then left f g (c.map (x.1,projIcc 0 1 zero_le_one (-x.2)))
  else if x.2 ≤ 1 then mid f g (x.1,projIcc 0 1 zero_le_one x.2)
  else right f g (d.map (x.1,projIcc 0 1 zero_le_one (x.2 - 1)))

theorem strip_cont : Continuous (strip c d) := by
  have hc := continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)
  have h : Continuous fun x : L × ℝ =>
      if x.2 ≤ 1 then mid f g (x.1,projIcc 0 1 zero_le_one x.2)
      else right f g (d.map (x.1,projIcc 0 1 zero_le_one (x.2 - 1))) := by
    refine continuous_if_le continuous_snd continuous_const
      ((mid_cont f g).comp (continuous_fst.prodMk (hc.comp continuous_snd))).continuousOn
      ((right_cont f g).comp (d.map.continuous.comp (continuous_fst.prodMk
        (hc.comp (continuous_snd.sub continuous_const))))).continuousOn ?_
    intro x e
    rw [e,sub_self,show projIcc (0 : ℝ) 1 zero_le_one 1 = (1 : I) from
      projIcc_val zero_le_one (1 : I),show projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : I) from
      projIcc_val zero_le_one (0 : I),mid_one,d.zero]
  refine continuous_if_le continuous_snd continuous_const
    ((left_cont f g).comp (c.map.continuous.comp (continuous_fst.prodMk
      (hc.comp continuous_snd.neg)))).continuousOn h.continuousOn ?_
  intro x e
  rw [e,neg_zero,ite_eq_left zero_le_one,show projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : I) from
    projIcc_val zero_le_one (0 : I),mid_zero,c.zero]

theorem strip_left (l : L) (t : I) : strip c d (l,-t.val) = left f g (c.map (l,t)) := by
  simp only [strip,ite_eq_left (neg_nonpos.mpr t.prop.1),neg_neg,projIcc_val]

theorem strip_right (l : L) (t : I) : strip c d (l,1+t.val) = right f g (d.map (l,t)) := by
  have ht := t.prop.1
  by_cases h : t = 0
  · subst t
    simp only [strip,show (0 : I).val = (0 : ℝ) from rfl,add_zero,ite_eq_right (not_le.mpr zero_lt_one),
      ite_eq_left le_rfl,d.zero]
    rw [show projIcc (0 : ℝ) 1 zero_le_one 1 = (1 : I) from projIcc_val zero_le_one (1 : I),
      mid_one]
  have hp : 0 < t.val := lt_of_le_of_ne ht (fun e => h (Subtype.ext e.symm))
  simp only [strip,ite_eq_right (show ¬ 1+t.val ≤ 0 by linarith),
    ite_eq_right (show ¬ 1+t.val ≤ 1 by linarith),add_sub_cancel_left,projIcc_val]

theorem strip_mid (l : L) (t : I) : strip c d (l,t.val) = mid f g (l,t) := by
  by_cases h : t = 0
  · subst t
    simpa only [show (0 : I).val = (0 : ℝ) from rfl,neg_zero,c.zero,mid_zero] using strip_left c d l 0
  have hp : 0 < t.val := lt_of_le_of_ne t.prop.1 (fun e => h (Subtype.ext e.symm))
  simp only [strip,ite_eq_right hp.not_ge,ite_eq_left t.prop.2,projIcc_val]

theorem strip_cases {P : L × ℝ → D f g → Prop}
    (hl : ∀ l (t : I), P (l,-t.val) (left f g (c.map (l,t))))
    (hr : ∀ l (t : I), P (l,1+t.val) (right f g (d.map (l,t))))
    (hm : ∀ l (t : J), P (l,t.val.val) (center f g l t))
    (l : L) (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 2) : P (l,x) (strip c d (l,x)) := by
  rcases le_or_gt x 0 with h|h
  · let t : I := ⟨-x,neg_nonneg.mpr h,by linarith [hx.1]⟩
    have e := hl l t
    rw [← strip_left c d] at e
    simpa only [t,neg_neg] using e
  rcases le_or_gt 1 x with u|u
  · let t : I := ⟨x-1,sub_nonneg.mpr u,by linarith [hx.2]⟩
    have e := hr l t
    rw [← strip_right c d] at e
    simpa only [t,add_sub_cancel] using e
  let t : J := ⟨⟨x,h.le,u.le⟩,h,u⟩
  exact (show strip c d (l,x) = center f g l t from
    (strip_mid c d l t.val).trans (mid_center f g l t)).symm ▸ hm l t

theorem strip_inj {l k : L} {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 2) (hy : y ∈ Icc (-1 : ℝ) 2)
    (e : strip c d (l,x) = strip c d (k,y)) : (l,x) = (k,y) := by
  revert e
  apply strip_cases c d (P := fun a p => p = strip c d (k,y) → a = (k,y)) _ _ _ l x hx
  · intro i s
    apply strip_cases c d (P := fun a p => left f g (c.map (i,s)) = p → (i,-s.val) = a)
      _ _ _ k y hy
    · intro j t h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (c.injective (Sum.inl.inj h))
      rfl
    · exact fun _ _ h => nomatch h
    · exact fun _ _ h => nomatch h
  · intro i s
    apply strip_cases c d (P := fun a p => right f g (d.map (i,s)) = p → (i,1+s.val) = a)
      _ _ _ k y hy
    · exact fun _ _ h => nomatch h
    · intro j t h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (d.injective (Sum.inl.inj (Sum.inr.inj h)))
      rfl
    · exact fun _ _ h => nomatch h
  · intro i s
    apply strip_cases c d (P := fun a p => center f g i s = p → (i,s.val.val) = a)
      _ _ _ k y hy
    · exact fun _ _ h => nomatch h
    · exact fun _ _ h => nomatch h
    · intro j t h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h))
      rfl

end Chiral.Joint
