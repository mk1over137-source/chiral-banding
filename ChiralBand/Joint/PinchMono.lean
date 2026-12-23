-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PinchMesh

@[expose] public section

/-! Injectivity of the rational singular homology comparison in every degree.
We restrict just one correction on the boundary, without assuming a global
subdivision on the chain complex. -/
noncomputable section
namespace CapHomology.OpenCover
open CategoryTheory CategoryTheory.Limits HomologicalComplex Mesh.Radial Mesh.Universal

variable {X : Type} [TopologicalSpace X] (U V : Set X) (n : ℕ)
  (p : Q ⟶ (chains (simplex n)).X (n+1))

def correct : (small U V).X n ⟶ (small U V).X (n+1) :=
  (comparison U V).f n ≫ extend p (TopCat.of X) ≫ splitting U V (n+1)

theorem correct_piece {Y : TopCat.{0}} (f : Y ⟶ TopCat.of X)
    (v : chains Y ⟶ small U V) (e : v ≫ comparison U V = singular.map f) :
    v.f n ≫ correct U V n p = extend p Y ≫ v.f (n+1) := by
  rw [correct,← Category.assoc,← comp_f,e,← Category.assoc,← extend_nat,e.symm,
    comp_f,Category.assoc,Category.assoc,split_id,Category.comp_id]

theorem correct_comp :
    correct U V n p ≫ (comparison U V).f (n+1) =
      (comparison U V).f n ≫ extend p (TopCat.of X) := by
  let a := singular.map (left U V)
  let b := singular.map (right U V)
  let ev := HomologicalComplex.eval CapHomology.V (.down ℕ) n
  have sq := (IsPushout.of_hasPushout a b).map ev
  apply sq.hom_ext
  · change (pushout.inl a b).f n ≫ _ = (pushout.inl a b).f n ≫ _
    have e : pushout.inl a b ≫ comparison U V = singular.map (into U) := pushout.inl_desc _ _ _
    rw [← Category.assoc,correct_piece U V n p _ _ e,Category.assoc,← comp_f,e,
      ← Category.assoc,← comp_f,e,extend_nat]
  · change (pushout.inr a b).f n ≫ _ = (pushout.inr a b).f n ≫ _
    have e : pushout.inr a b ≫ comparison U V = singular.map (into V) := pushout.inr_desc _ _ _
    rw [← Category.assoc,correct_piece U V n p _ _ e,Category.assoc,← comp_f,e,
      ← Category.assoc,← comp_f,e,extend_nat]

theorem small_boundary (hU : IsOpen U) (hV : IsOpen V) (cov : U ∪ V = Set.univ)
    (z : Q ⟶ (small U V).X n) (w : Q ⟶ Cn X (n+1))
    (hz : z ≫ (comparison U V).f n = w ≫ d X n) :
    ∃ y : Q ⟶ (small U V).X (n+1), z = y ≫ (small U V).d (n+1) n := by
  obtain ⟨δ,hδ,sub⟩ := parts_scale U V (n+1) hU hV cov w
  obtain ⟨s,hs,r,hr⟩ := relative_mesh n δ hδ
  obtain ⟨u,v,he⟩ := sub s hs
  let i := singular.map (left U V)
  let j := singular.map (right U V)
  let x := u ≫ (pushout.inl i j).f (n+1) + v ≫ (pushout.inr i j).f (n+1)
  have hx : x ≫ (comparison U V).f (n+1) = w ≫ extend s (TopCat.of X) := by
    rw [he]
    unfold x
    rw [Preadditive.add_comp,Category.assoc,Category.assoc,← comp_f,← comp_f,
      comparison,pushout.inl_desc,pushout.inr_desc]
  have := mono_comparison U V n
  refine ⟨x - z ≫ correct U V n r,?_⟩
  rw [← cancel_mono ((comparison U V).f n),Category.assoc,
    ← (comparison U V).comm,← Category.assoc,Preadditive.sub_comp,hx,
    Category.assoc,correct_comp,← Category.assoc z,hz,Category.assoc w (d X n),
    ← Preadditive.comp_sub,Category.assoc]
  have h := hr (TopCat.of X)
  rw [Preadditive.sub_comp,Preadditive.sub_comp,Category.id_comp] at h
  unfold Mesh.Radial.d
  rw [Preadditive.sub_comp]
  rw [sub_right_comm] at h
  exact congrArg (fun a => w ≫ a) (sub_eq_zero.mp h).symm

theorem mono_all (hU : IsOpen U) (hV : IsOpen V) (cov : U ∪ V = Set.univ) :
    Mono (homologyMap (comparison U V) n) := by
  let A := small U V
  let B := chains (TopCat.of X)
  let f := comparison U V
  apply (ModuleCat.mono_iff_injective _).mpr
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  let e : Q ⟶ A.homology n := ModuleCat.ofHom ((LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight u)
  have ee : e.hom (1 : ℚ) = u := one_smul _ u
  have eh : e ≫ homologyMap f n = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change (homologyMap f n).hom (e.hom (1 : ℚ)) = 0
    rw [ee]
    exact hu
  let z := Projective.factorThru e (A.homologyπ n)
  have ze : z ≫ A.homologyπ n = e := Projective.factorThru_comp e _
  have zh : (z ≫ cyclesMap f n) ≫ B.homologyπ n = 0 := by
    rw [Category.assoc,← homologyπ_naturality,← Category.assoc,ze,eh]
  obtain ⟨A',π,hπ,w,hw⟩ :=
    (B.comp_homologyπ_eq_zero_iff_up_to_refinements (n+1) n (ChainComplex.prev ℕ n)
      (z ≫ cyclesMap f n)).mp zh
  let x := Projective.factorThru (𝟙 Q) π ≫ w
  have ex : z ≫ cyclesMap f n = x ≫ B.toCycles (n+1) n := by
    unfold x
    rw [Category.assoc,← hw,← Category.assoc,Projective.factorThru_comp,Category.id_comp]
  have hx : (z ≫ A.iCycles n) ≫ f.f n = x ≫ B.d (n+1) n := by
    rw [Category.assoc,← cyclesMap_i,← Category.assoc,ex,Category.assoc,toCycles_i]
  obtain ⟨y,hy⟩ := small_boundary U V n hU hV cov (z ≫ A.iCycles n) x hx
  have ey : z = y ≫ A.toCycles (n+1) n := by
    rw [← cancel_mono (A.iCycles n),Category.assoc,toCycles_i]
    exact hy
  have ez : e = 0 := by
    rw [← ze,ey,Category.assoc,toCycles_comp_homologyπ,Limits.comp_zero]
  rw [← ee,ez]
  rfl

end CapHomology.OpenCover
