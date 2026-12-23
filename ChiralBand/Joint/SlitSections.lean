-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.MatchBranch

@[expose] public section

/-! Continuous choices on the two slits. The only topological input on
each slit is contraction, and on each piece of the overlap, connectedness. -/
noncomputable section
namespace Slit
open Topology Set
open scoped Classical unitInterval
variable {B X Y : Type} [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]

structure Atlas (B : Type) [TopologicalSpace B] where
  U : Bool → Set B
  op : ∀ i, IsOpen (U i)
  contract : ∀ i, ContractibleSpace ↥(U i)
  both : ∀ b, b ∈ U false ∨ b ∈ U true
  core : Set B
  wing : Bool → Set B
  o : B
  middle : o ∈ core
  centre : IsPreconnected core
  outer : ∀ i, IsPreconnected (wing i)
  inside : core ⊆ U false ∩ U true
  sides : ∀ i, wing i ⊆ U false ∩ U true
  parts : ∀ b ∈ U false ∩ U true, b ∈ core ∨ ∃ i, b ∈ wing i
  test : Bool → Set B
  near : ∀ i, test i ∩ (U false ∩ U true) ⊆ core ∪ wing i

structure Sheet (p : X → B) (U : Set B) where
  s : B → X
  c : ContinuousOn s U
  pr : ∀ b ∈ U, p (s b) = b

variable {p : X → B} {U V Z : Set B}

theorem Sheet.extend (hp : IsCoveringMap p) (f : Sheet p U) (g : Sheet p V)
    (hz : IsPreconnected Z) (hi : Z ⊆ U ∩ V) {a : B} (ha : a ∈ Z) (he : f.s a = g.s a) :
    EqOn f.s g.s Z := by
  have := isPreconnected_iff_preconnectedSpace.mp hz
  have hf := (f.c.mono (hi.trans inter_subset_left)).domRestrict
  have hg := (g.c.mono (hi.trans inter_subset_right)).domRestrict
  have eq : p ∘ Z.domRestrict f.s = p ∘ Z.domRestrict g.s :=
    funext fun z ↦ (f.pr _ (hi z.property).1).trans (g.pr _ (hi z.property).2).symm
  have h := hp.eq_of_comp_eq hf hg eq ⟨a,ha⟩ he
  exact fun x hx ↦ congrFun h ⟨x,hx⟩

theorem sectionExists [LocallyPathConnectedSpace B] (hp : IsCoveringMap p)
    (hu : IsOpen U) (hc : ContractibleSpace ↥U) {a : B} (ha : a ∈ U) (x : p ⁻¹' {a}) :
    ∃ f : Sheet p U, f.s a = x.val := by
  have := hu.locallyPathConnectedSpace
  obtain ⟨F,hF,he⟩ := (hp.existsUnique_continuousMap_lifts
    (⟨Subtype.val,continuous_subtypeVal⟩ : C(↥U,B)) ⟨a,ha⟩ x.val x.property).exists
  let f (b : B) := if h : b ∈ U then F ⟨b,h⟩ else x.val
  have e (b : U) : f b.val = F b := dite_eq_left b.property
  refine ⟨⟨f,continuousOn_iff_continuous_domRestrict.mpr
    (F.continuous.congr fun b ↦ (e b).symm),?_⟩,(e ⟨a,ha⟩).trans hF⟩
  intro b hb
  exact (congrArg p (e ⟨b,hb⟩)).trans (congrFun he ⟨b,hb⟩)

def Twists (A : Atlas B) (p : X → B) : Prop :=
  ∀ i, ∀ f : C(↥(A.test i),X), (∀ z, p (f z) = z.val) → False

structure Pair (A : Atlas B) (p : X → B) where
  piece : ∀ i, Sheet p (A.U i)
  start : (piece false).s A.o = (piece true).s A.o

variable {A : Atlas B}

theorem Pair.overlap (P : Pair A p) (hp : IsCoveringMap p) (ht : Twists A p)
    (b : B) (hb : b ∈ A.U false ∩ A.U true) :
    (P.piece false).s b = (P.piece true).s b ↔ b ∈ A.core := by
  let f := P.piece false
  let g := P.piece true
  have eq : EqOn f.s g.s A.core := f.extend hp g A.centre A.inside A.middle P.start
  refine ⟨fun h ↦ ?_,fun hm ↦ eq hm⟩
  rcases A.parts b hb with hm|⟨i,hi⟩
  · exact hm
  have ei := f.extend hp g (A.outer i) (A.sides i) hi h
  let k (x : B) := if x ∈ A.U false then f.s x else g.s x
  have cl : ContinuousOn k (A.U false ∩ A.test i) :=
    f.c.congr_mono (fun _ hx ↦ ite_eq_left hx.1) inter_subset_left
  have cr : ContinuousOn k (A.U true ∩ A.test i) := by
    refine g.c.congr_mono ?_ inter_subset_left
    intro x hx
    unfold k
    split
    · exact (eq.union ei) (A.near i ⟨hx.2,by exact ⟨by assumption,hx.1⟩⟩)
    · rfl
  have hcont : ContinuousOn k (A.test i) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : ContinuousOn ((A.test i).domRestrict k) (Subtype.val ⁻¹' A.U false) :=
      cl.comp continuous_subtypeVal.continuousOn fun z hz ↦ ⟨hz,z.property⟩
    have h2 : ContinuousOn ((A.test i).domRestrict k) (Subtype.val ⁻¹' A.U true) :=
      cr.comp continuous_subtypeVal.continuousOn fun z hz ↦ ⟨hz,z.property⟩
    have hc := h1.union_of_isOpen h2 ((A.op _).preimage continuous_subtypeVal)
      ((A.op _).preimage continuous_subtypeVal)
    exact continuousOn_univ.mp (hc.mono fun z _ ↦ A.both z.val)
  exfalso
  apply ht i ⟨_,hcont.domRestrict⟩
  intro z
  change p (k z.val) = z.val
  unfold k
  split
  · exact f.pr _ (by assumption)
  · exact g.pr _ ((A.both z.val).resolve_left (by assumption))

end Slit
