-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.JointStrip

@[expose] public section

/-! The product chart after removing the two outer slices. -/
noncomputable section
namespace Chiral.Joint
open Topology Set DoubleCyl
open scoped unitInterval

variable {L W A : Type} [TopologicalSpace L] [TopologicalSpace W] [TopologicalSpace A]
  {f : C(L,W)} {g : C(L,A)}

variable (c : Sleeve f) (d : Sleeve g)

abbrev Depth := ↥(Ioo (-1 : ℝ) 2)

def bridge (z : L × Depth) : D f g := strip c d (z.1,z.2.val)

theorem bridge_mid (l : L) (t : I) : mid f g (l,t) ∈ range (bridge c d) :=
  ⟨(l,⟨t.val,by constructor <;> linarith [t.prop.1,t.prop.2]⟩),strip_mid c d l t⟩

theorem bridge_cases (p : D f g) (h : p ∈ range (bridge c d)) :
    (∃ l t, t ≠ 1 ∧ left f g (c.map (l,t)) = p) ∨
    (∃ l t, t ≠ 1 ∧ right f g (d.map (l,t)) = p) ∨
    (∃ l t, center f g l t = p) := by
  obtain ⟨⟨l,x⟩,rfl⟩ := h
  refine strip_cases c d (P := fun z q => z.2 ∈ Ioo (-1 : ℝ) 2 →
    (∃ i t, t ≠ 1 ∧ left f g (c.map (i,t)) = q) ∨
    (∃ i t, t ≠ 1 ∧ right f g (d.map (i,t)) = q) ∨
    (∃ i t, center f g i t = q)) ?_ ?_ ?_ l x.val (Ioo_subset_Icc_self x.prop) x.prop
  · intro i t ht
    refine Or.inl ⟨i,t,?_,rfl⟩
    rintro rfl
    exact lt_irrefl (-1 : ℝ) ht.1
  · intro i t ht
    refine Or.inr (Or.inl ⟨i,t,?_,rfl⟩)
    rintro rfl
    exact (by norm_num : ¬ (1 : ℝ) + 1 < 2) ht.2
  · exact fun i t _ => Or.inr (Or.inr ⟨i,t,rfl⟩)

theorem bridge_open : IsOpen (range (bridge c d)) := by
  rw [open_iff]
  refine ⟨?_,?_,?_⟩
  · convert c.opened using 1
    ext w
    constructor
    · intro h
      rcases bridge_cases c d _ h with ⟨l,t,ht,e⟩|⟨_,_,_,e⟩|⟨_,_,e⟩
      · exact ⟨l,t,ht,Sum.inl.inj e⟩
      · exact nomatch e
      · exact nomatch e
    · rintro ⟨l,t,ht,rfl⟩
      have u : t.val < 1 := lt_of_le_of_ne t.prop.2 (fun e => ht (Subtype.ext e))
      exact ⟨(l,⟨-t.val,by constructor <;> linarith [t.prop.1]⟩),strip_left c d l t⟩
  · convert d.opened using 1
    ext a
    constructor
    · intro h
      rcases bridge_cases c d _ h with ⟨_,_,_,e⟩|⟨l,t,ht,e⟩|⟨_,_,e⟩
      · exact nomatch e
      · exact ⟨l,t,ht,Sum.inl.inj (Sum.inr.inj e)⟩
      · exact nomatch e
    · rintro ⟨l,t,ht,rfl⟩
      have u : t.val < 1 := lt_of_le_of_ne t.prop.2 (fun e => ht (Subtype.ext e))
      exact ⟨(l,⟨1+t.val,by constructor <;> linarith [t.prop.1]⟩),strip_right c d l t⟩
  · rw [show mid f g ⁻¹' range (bridge c d) = univ from
      eq_univ_of_forall fun z => bridge_mid c d z.1 z.2]
    exact isOpen_univ

theorem bridge_embedding [CompactSpace L] [T2Space W] [T2Space A] :
    IsOpenEmbedding (bridge c d) := by
  have inj : Function.Injective f := by
    intro a b e
    rw [← c.zero,← c.zero] at e
    exact (Prod.mk.inj (c.injective e)).1
  have : T2Space L := (f.continuous.isClosedEmbedding inj).isEmbedding.t2Space
  let K := ↥(Icc (-1 : ℝ) 2)
  let big : L × K → D f g := fun z => strip c d (z.1,z.2.val)
  have hc : Continuous big :=
    (strip_cont c d).comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  have hi : Function.Injective big := by
    rintro ⟨l,x⟩ ⟨k,y⟩ e
    obtain ⟨u,v⟩ := Prod.mk.inj (strip_inj c d x.prop y.prop (l := l) (k := k) e)
    exact Prod.ext u (Subtype.ext v)
  let j : Depth → K := fun x => ⟨x.val,Ioo_subset_Icc_self x.prop⟩
  have hj : IsEmbedding j :=
    IsEmbedding.of_comp (continuous_subtypeVal.subtype_mk _) continuous_subtypeVal
      IsEmbedding.subtypeVal
  exact ⟨(hc.isClosedEmbedding hi).isEmbedding.comp (IsEmbedding.id.prodMap hj),bridge_open c d⟩

end Chiral.Joint
