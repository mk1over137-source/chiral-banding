-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.MatchBoundary

@[expose] public section

/-!
# Extending a marked homeomorphism over both branch arcs

The open part has two sheets. On every remaining fibre there is only one
point. Compactness makes the extension continuous in both directions.
-/
noncomputable section
namespace MatchBoundary

variable {X Y B Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace B] [TopologicalSpace Z]

def cut (f : C(X,B)) (U : Set B) : C(↥(f ⁻¹' U), ↥U) :=
  ⟨U.restrictPreimage f, f.continuous.restrictPreimage⟩

structure Double (f : C(X,B)) (U : Set B) : Prop where
  onto : Function.Surjective f
  branch : ∀ b ∉ U, ∀ a a', f a = b → f a' = b → a = a'
  sheets : IsCoveringMap (cut f U)
  two : ∀ b, Nat.card (cut f U ⁻¹' {b}) = 2
  path : PathConnectedSpace ↥(f ⁻¹' U)
  localPath : LocallyPathConnectedSpace ↥(f ⁻¹' U)

def liftMark (f : C(X,B)) (U : Set B) (i : C(Z,X)) (m : C(Z,B))
    (h : f.comp i = m) : C(↥(m ⁻¹' U),↥(f ⁻¹' U)) :=
  ⟨fun z ↦ ⟨i z.val, show f (i z.val) ∈ U by
    exact (show f (i z.val) = m z.val from DFunLike.congr_fun h z.val).symm ▸ (show m z.val ∈ U from z.property)⟩,
    (i.continuous.comp continuous_subtypeVal).subtype_mk _⟩

theorem liftMark_injective (f : C(X,B)) (U : Set B) (i : C(Z,X)) (m : C(Z,B))
    (h : f.comp i = m) (hi : Function.Injective i) :
    Function.Injective (liftMark f U i m h) :=
  fun _ _ e ↦ Subtype.ext (hi (congrArg Subtype.val e))

theorem marked_cut (f : C(X,B)) (U : Set B) (i : C(Z,X)) (m : C(Z,B)) (h : f.comp i = m) :
    (cut f U).comp (liftMark f U i m h) = cut m U :=
  ContinuousMap.ext fun z ↦ Subtype.ext (DFunLike.congr_fun h z.val)

theorem branched [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y] [T2Space B]
    (f : C(X,B)) (g : C(Y,B)) (U : Set B) (ho : IsOpen U)
    (hf : Double f U) (hg : Double g U)
    (i : C(Z,X)) (j : C(Z,Y)) (hi : Function.Injective i) (hj : Function.Injective j)
    (m : C(Z,B)) (hm : f.comp i = m) (hn : g.comp j = m)
    (hz : PreconnectedSpace ↥(m ⁻¹' U)) (o : ↥(m ⁻¹' U)) (hd : Detects (cut m U) o) :
    ∃ E : X ≃ₜ Y, (∀ x, g (E x) = f x) ∧ ∀ z, E (i z) = j z := by
  have := hf.path
  have := hf.localPath
  have := hg.path
  have := hg.localPath
  obtain ⟨e,he,hs⟩ := regular _ _ hf.sheets hg.sheets _ _
    (liftMark_injective f U i m hm hi) (liftMark_injective g U j m hn hj)
    _ (marked_cut f U i m hm) (marked_cut g U j m hn) o hd (hf.two _) (hg.two _)
  obtain ⟨E,hE,hk⟩ := BranchExtend.extend f g U ho hf.onto hg.onto hf.branch hg.branch e
    (fun x ↦ congrArg Subtype.val (he x))
  refine ⟨E,hE,fun z ↦ ?_⟩
  by_cases h : m z ∈ U
  · let u : ↥(m ⁻¹' U) := ⟨z,h⟩
    exact (hk (liftMark f U i m hm u)).trans (congrArg Subtype.val (hs u))
  · exact hg.branch (m z) h _ _ ((hE _).trans (DFunLike.congr_fun hm z))
      (DFunLike.congr_fun hn z)

end MatchBoundary
