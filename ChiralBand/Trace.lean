module

public import ChiralBand.Pillow

@[expose] public section

section
open CategoryTheory hiding Core IsPreconnected Injective
open CategoryTheory.Limits HomologicalComplex Topology
open scoped unitInterval ComplexConjugate ContinuousMap
open Function (Injective Surjective Bijective LeftInverse FactorsThrough)
open Category (assoc)
open ContinuousMap (Homotopic)
open Real (sqrt sq_sqrt sqrt_nonneg sqrt_pos sqrt_sq norm_of_nonneg norm_eq_abs)
open Complex (norm_real ofReal_ne_zero ofReal_one mul_conj normSq_eq_norm_sq continuous_ofReal ofReal_pow ofReal_add ofReal_sub ofReal_mul ofReal_inv conj_ofReal)
open TopCat (ofHom)
open Preadditive (add_comp sub_comp comp_add comp_sub neg_comp sum_comp comp_neg)
open Linear (smul_comp comp_smul)
open Module (finrank finrank_prod)
open ConcreteCategory (congr_hom)
open ContinuousMap (coe_mk)
open PathConnectedSpace (somePath)
open ChainComplex (next_nat_succ)
open ContractibleSpace (hequiv_unit)
open DFunLike (congr_fun)
open IsCancelSMul (right_cancel)
open EuclideanSpace (norm_sq_eq)
open Nat (card card_congr)
open QuotientGroup (mk_surjective)
open Classical (arbitrary)
open Continuous (subtype_mk)
open ContinuousMap renaming id → idMap, const → constMap, ext → map_ext
noncomputable section
open CapHomology (S1)
noncomputable section
namespace Chiral
open SphereBand LensTower LensBranch TorusChart MatchBoundary
namespace SmoothData
variable (R : SmoothData)
def left : C(L9,Space) := ⟨transport (R.f.symm.trans (chart exactAdjust)),cont_transport _⟩
def right : C(L9,Space) :=
  ⟨transport ((R.g.trans reflectSpace.symm).trans (chart exactAdjust)),cont_transport _⟩
end SmoothData
end Chiral
namespace Chiral.SmoothData
section
open SphereBand BandCharts ChiralBand Set
variable (R : SmoothData)
def region := R.e '' box R.a
def ball : Set Space := includeSet R.region
def exterior : Set Space := (includeSet (interior R.region))ᶜ
def regular : Set ↥R.exterior := Subtype.val ⁻¹' (includeSet R.K)ᶜ
lemma cptRegion : IsCompact R.region := by
  have hc : IsCompact (box R.a) := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  exact hc.image_of_continuousOn (R.e.continuousOn.mono R.source)
lemma closedBall : IsClosed R.ball :=
  (R.cptRegion.image OnePoint.continuous_coe).isClosed
lemma closedExterior : IsClosed R.exterior :=
  (OnePoint.isOpen_image_coe.mpr (isOpen_interior (s := R.region))).isClosed_compl
lemma covers : R.ball ∪ R.exterior = univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  by_cases h : x ∈ includeSet (interior R.region)
  · exact Or.inl (image_mono interior_subset h)
  · exact Or.inr h
lemma agreeOnExterior (x : R.exterior) :
    x.val ∈ includeSet R.K ↔ x.val ∈ includeSet R.J := by
  have hx := x.property
  change x.val ∉ includeSet (interior R.region) at hx
  constructor
  · rintro ⟨p,hp,he⟩
    exact ⟨p,(R.outside p (fun h ↦ hx ⟨p,h,he⟩)).mp hp,he⟩
  · rintro ⟨p,hp,he⟩
    exact ⟨p,(R.outside p (fun h ↦ hx ⟨p,h,he⟩)).mpr hp,he⟩
lemma openRegular : IsOpen R.regular :=
  ((knot_cpt R.smooth).image OnePoint.continuous_coe).isClosed.isOpen_compl.preimage
    continuous_subtypeVal
lemma regularLeft (x : R.exterior) : x ∈ R.regular ↔ x.val ∉ includeSet R.K := Iff.rfl
lemma regularRight (x : R.exterior) : x ∈ R.regular ↔ x.val ∉ includeSet R.J :=
  not_congr (R.agreeOnExterior x)
end
section
open SphereBand LensTower MatchBoundary Set
section
variable {R : SmoothData} {p : C(L9,Space)}
structure TorusBox (R : SmoothData) (p : C(L9,Space)) where
  a : Pillow.Solid ≃ₜ ↥(p ⁻¹' R.ball)
  wall : ∀ s t (r : I), p (a ((0,Dual.standard.q (s,r)),t)).val ∈ R.exterior ↔ r = 1
namespace TorusBox
variable (B : TorusBox R p)
def j : C(Pillow.Torus, ↥(p ⁻¹' R.exterior)) :=
  ⟨fun z ↦ ⟨(B.a (Pillow.rim z)).val, (B.wall z.1 z.2 1).mpr rfl⟩,
    (continuous_subtypeVal.comp (B.a.continuous.comp Pillow.rim.continuous)).subtype_mk _⟩
def filling : Dual.Filling Dual.standard B.j where
  i := ⟨Subtype.val,continuous_subtypeVal⟩
  a := ⟨fun x ↦ (B.a x).val,continuous_subtypeVal.comp B.a.continuous⟩
  inj := Subtype.val_injective
  emb := IsEmbedding.subtypeVal.comp B.a.isEmbedding
  cover := by
    intro y
    have h : p y ∈ R.ball ∪ R.exterior := by rw [R.covers]; trivial
    rcases h with h|h
    · exact Or.inr ⟨B.a.symm ⟨y,h⟩,congrArg Subtype.val (B.a.apply_symm_apply _)⟩
    · exact Or.inl ⟨⟨y,h⟩,rfl⟩
  seam := by
    intro x s t r
    change x.val = (B.a ((0,Dual.standard.q (s,r)),t)).val ↔ _
    constructor
    · intro h
      have hr := (B.wall s t r).mp (by rw [← h]; exact x.property)
      subst r
      exact ⟨Subtype.ext h,rfl⟩
    · rintro ⟨rfl,rfl⟩
      rfl
end TorusBox
end
section
variable {R : SmoothData} {p : C(L9,Space)} {K : Set Space}
structure MarkedBox (R : SmoothData) (K : Set Space) where
  e : Pillow.Ball ≃ₜ ↥R.ball
  wall : ∀ x, (e x).val ∈ R.exterior ↔ x ∈ Pillow.wall
  branches : ∀ x, (e x).val ∈ K ↔ x ∈ Pillow.branch
namespace MarkedBox
variable (B : MarkedBox R K) (p : C(L9,Space))
def q : C(↥(p ⁻¹' R.ball), Pillow.Ball) :=
  ⟨fun x ↦ B.e.symm (cut p R.ball x),B.e.symm.continuous.comp (cut p R.ball).continuous⟩
lemma eq_iff (x : ↥(p ⁻¹' R.ball)) (y : Pillow.Ball) :
    B.q p x = y ↔ p x.val = (B.e y).val :=
  B.e.symm_apply_eq.trans Subtype.ext_iff
def fibreMap (y : Pillow.Ball) :
    ↥(B.q p ⁻¹' {y}) ≃ ↥(p ⁻¹' {(B.e y).val}) where
  toFun x := ⟨x.val.val,(B.eq_iff p _ y).mp x.property⟩
  invFun x := by
    have h : p x.val = (B.e y).val := x.property
    have hx : p x.val ∈ R.ball := by rw [h]; exact (B.e y).property
    exact ⟨⟨x.val,hx⟩,(B.eq_iff p _ _).mpr h⟩
  left_inv _ := rfl
  right_inv _ := rfl
lemma cover (hp : IsDouble K p) :
    IsCoveringMap (cut (B.q p) Pillow.branchᶜ) := by
  apply IsCoveringMapOn.isCoveringMap_restrictPreimage
  apply ((hp.2.2.1.restrictPreimage R.ball).homeomorph_comp B.e.symm).mono
  exact fun y hy ↦ (not_congr (B.branches y)).mpr hy
lemma sliced (hp : IsDouble K p) (hs : Pillow.Slice (B.q p)) :
    ∃ T : TorusBox R p, ∀ x, p (T.a x).val = (B.e (Pillow.proj x)).val := by
  have : CompactSpace ↥(p ⁻¹' R.ball) :=
    isCompact_iff_compactSpace.mp (R.closedBall.preimage p.continuous).isCompact
  have hq := B.cover p hp
  obtain ⟨hu,_,_,ho,ht,_⟩ := hp
  have onto : Surjective (B.q p) := by
    intro y
    obtain ⟨x,hx⟩ := hu.surjective (B.e y).val
    exact ⟨⟨x,show p x ∈ R.ball by rw [hx]; exact (B.e y).property⟩,(B.eq_iff p _ _).mpr hx⟩
  have one (y : Pillow.Ball) (hy : y ∉ Pillow.branchᶜ)
      (x z : ↥(p ⁻¹' R.ball)) (hx : B.q p x = y) (hz : B.q p z = y) : x = z := by
    have h := ho _ ((B.branches y).mpr (not_not.mp hy))
    have hu := (Nat.card_eq_one_iff_unique.mp ((card_congr (B.fibreMap p y)).trans h)).1
    exact congrArg Subtype.val (hu.elim ⟨x,hx⟩ ⟨z,hz⟩)
  have two (y : ↥(Pillow.branchᶜ : Set Pillow.Ball)) :
      card (cut (B.q p) Pillow.branchᶜ ⁻¹' {y}) = 2 :=
    (card_congr (fibres _ _ _)).trans ((card_congr (B.fibreMap p y.val)).trans
      (ht _ ((not_congr (B.branches _)).mpr y.property)))
  obtain ⟨a,ha⟩ := Pillow.extendSlice _ hs onto one hq two
  have hh (x : Pillow.Solid) := (B.eq_iff p (a x) _).mp (ha x)
  refine ⟨⟨a,?_⟩,hh⟩
  intro s t r
  rw [hh,B.wall,Pillow.polar_wall]
end MarkedBox
end
end
end Chiral.SmoothData
namespace Chiral.SmoothData.MarkedBox
open SphereBand LensTower LensBranch.Local Set Filter
lemma noEvenRoot (r : ℂ) (hr : r ≠ 0) (f : Circle → ℂ) (hf : Continuous f)
    (hsq : ∀ z, (f z)^2 = (r * (z : ℂ))^2) (he : f (-1) = f 1) : False := by
  let g : Circle → ℂ := fun z => f z / ↑z
  have hg : Continuous g := hf.div (show Continuous (fun z : Circle => (z : ℂ)) by fun_prop) Circle.coe_ne_zero
  have sq (z : Circle) : (g z)^2 = r^2 := by
    unfold g
    rw [div_pow,hsq,mul_pow,mul_div_cancel_right₀ _ (pow_ne_zero _ (Circle.coe_ne_zero z))]
  have fin : (range g).Finite := by
    apply (show ({r,-r} : Set ℂ).Finite by simp).subset
    rintro _ ⟨z,rfl⟩
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (sq z)
  have hne : g (-1) ≠ g 1 := by
    intro h
    simp [g,he] at h
    have hz : f 1 = 0 := by linear_combination (-1/2 : ℂ) * h
    have hh := hsq 1
    simp [hz] at hh
    exact pow_ne_zero 2 hr hh.symm
  exact (isPreconnected_range hg).infinite_of_nontrivial
    ⟨_,mem_range_self (-1),_,mem_range_self 1,hne⟩ fin
private lemma smallCircle {A : Set ℂ} (hA : A ∈ 𝓝 0) :
    ∃ r : ℂ, r ≠ 0 ∧ ∀ z : Circle, (r * (z : ℂ))^2 ∈ A := by
  have hnear : (fun z : ℂ => z^2) ⁻¹' A ∈ 𝓝 0 := by
    apply (continuous_id'.pow 2).continuousAt.preimage_mem_nhds
    change A ∈ 𝓝 ((0 : ℂ)^2)
    rwa [zero_pow (by decide : (2:ℕ) ≠ 0)]
  obtain ⟨ε,hε,hsmall⟩ := Metric.mem_nhds_iff.mp hnear
  let r : ℂ := ↑(ε/2)
  have hr : r ≠ 0 := by unfold r; exact_mod_cast (by positivity : (ε/2 : ℝ) ≠ 0)
  refine ⟨r,hr,fun z => ?_⟩
  apply hsmall
  rw [Metric.mem_ball,dist_zero_right,norm_mul,Circle.norm_coe,mul_one]
  unfold r
  rw [norm_real, norm_of_nonneg (by positivity)]
  linarith
variable {R : SmoothData} {K : Set Space}
open LensBranch in
lemma localObstruction (p : C(L9,Space)) (hp : IsDouble K p)
    {U : Set Space} {x : Space} (hu : U ∈ 𝓝 x) (hx : x ∈ K)
    (s : C(↥(U ∩ Kᶜ),L9)) (hs : ∀ v, p (s v) = v.val) : False := by
  obtain ⟨e,h,he⟩ := hp.2.2.2.2.2
  let F := e.trans sphereHomeo.symm
  have branch_of (y : Space) (hy : y ∈ K) : F y ∈ branch := by
    change sphereHomeo.symm (e y) ∈ branch
    rw [← projection_branch_iff,← h]
    exact mem_image_of_mem _ hy
  obtain ⟨D,g,u,hd,h0,cg,cu,un,gd⟩ := transversal (branch_of x hx)
  let d (z : ℂ) := F.symm (g z)
  have cd : ContinuousOn d D := F.symm.continuous.comp_continuousOn cg
  have hnear : D ∩ d ⁻¹' U ∈ 𝓝 (0 : ℂ) := by
    apply inter_mem hd
    apply (cd.continuousAt hd).preimage_mem_nhds
    unfold d
    rwa [h0,F.symm_apply_apply]
  obtain ⟨r,hr,close⟩ := smallCircle hnear
  let v (z : Circle) := (r * (z : ℂ))^2
  have hv : Continuous v := by unfold v; fun_prop
  have reg (z : Circle) : d (v z) ∈ U ∩ Kᶜ := by
    refine ⟨(close z).2,?_⟩
    intro h
    have hb := branch_of _ h
    unfold d at hb
    rw [F.apply_symm_apply] at hb
    have hz : disc (g (v z)) = 0 := sub_eq_zero.mpr hb
    rw [gd _ (close z).1] at hz
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero hr (Circle.coe_ne_zero z)))
      (pow_ne_zero _ (un _)) hz
  let t : Circle → ↥(U ∩ Kᶜ) := fun z => ⟨d (v z),reg z⟩
  have ht : Continuous t := (cd.comp_continuous hv (fun z => (close z).1)).subtype_mk _
  let f : Circle → ℂ := fun z => signed (s (t z)) / u (v z)
  have hf : Continuous f :=
    (cont_signed.comp (s.continuous.comp ht)).div (cu.comp hv) (fun _ => un _)
  apply noEvenRoot r hr f hf
  · intro z
    have hm : F.symm (branchMap (s (t z))) = F.symm (g (v z)) := by
      change transport e (s (t z)) = (t z).val
      rw [←he,hs]
    unfold f
    rw [div_pow,signed_sq,F.symm.injective hm,gd _ (close z).1,
      mul_div_cancel_right₀ _ (pow_ne_zero _ (un _))]
  · have h : v (-1) = v 1 := by simp [v]
    unfold f t
    simp only [h]
lemma noSection (B : MarkedBox R K) (p : C(L9,Space)) (hp : IsDouble K p)
    {N : Set Pillow.Ball} (ho : IsOpen N) {w : Pillow.Ball} (hw : w ∈ N)
    (hb : w ∈ Pillow.branch) (hi : w ∉ Pillow.wall)
    (s : C(↥(N ∩ Pillow.branchᶜ),↥(p ⁻¹' R.ball))) (hs : ∀ v, B.q p (s v) = v.val) : False := by
  have hu := ho.preimage B.e.symm.continuous
  obtain ⟨V,hV,he⟩ := (isOpen_induced_iff (f := (Subtype.val : ↥R.ball → Space))).mp hu
  let U : Set Space := V ∩ R.exteriorᶜ
  have hh : U ∈ 𝓝 (B.e w).val := by
    apply (hV.inter R.closedExterior.isOpen_compl).mem_nhds
    refine ⟨?_,(not_congr (B.wall w)).mpr hi⟩
    change B.e w ∈ (Subtype.val : ↥R.ball → Space) ⁻¹' V
    rwa [he,mem_preimage,B.e.symm_apply_apply]
  have mb (x : ↥(U ∩ Kᶜ)) : x.val ∈ R.ball :=
    (show x.val ∈ R.ball ∪ R.exterior by rw [R.covers]; trivial).resolve_right x.property.1.2
  let u (x : ↥(U ∩ Kᶜ)) : ↥R.ball := ⟨x.val,mb x⟩
  have hmem (x : ↥(U ∩ Kᶜ)) : B.e.symm (u x) ∈ N ∩ Pillow.branchᶜ := by
    constructor
    · change u x ∈ B.e.symm ⁻¹' N
      rw [← he]
      exact x.property.1.1
    · intro h
      have hx := (B.branches _).mpr h
      rw [B.e.apply_symm_apply] at hx
      exact x.property.2 hx
  let t : ↥(U ∩ Kᶜ) → ↥(N ∩ Pillow.branchᶜ) :=
    fun x => ⟨B.e.symm (u x),hmem x⟩
  have ht : Continuous t :=
    (B.e.symm.continuous.comp (continuous_subtypeVal.subtype_mk mb)).subtype_mk _
  let ss : C(↥(U ∩ Kᶜ),L9) :=
    ⟨fun x => (s (t x)).val,continuous_subtypeVal.comp (s.continuous.comp ht)⟩
  apply localObstruction p hp hh ((B.branches w).mpr hb) ss
  intro x
  have h := (B.eq_iff p _ _).mp (hs (t x))
  change p (ss x) = (B.e (B.e.symm (u x))).val at h
  rw [B.e.apply_symm_apply] at h
  exact h
end Chiral.SmoothData.MarkedBox
namespace Slit
open Set
open scoped Classical
section
variable {B X Y : Type} [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
variable {p : X → B} {q : Y → B} {A : Atlas B}
section
structure Labels (A : Atlas B) (p : X → B) where
  a : Pair A p
  b : Pair A p
  apart : ∀ i x, x ∈ A.U i → (a.piece i).s x ≠ (b.piece i).s x
lemma labels [LocallyPathConnectedSpace B] (A : Atlas B) (hp : IsCoveringMap p)
    (two : ∀ b, card (p ⁻¹' {b}) = 2) : Nonempty (Labels A p) := by
  have := (Nat.card_pos_iff.mp (show 0 < card (p ⁻¹' {A.o}) by rw [two]; decide)).1
  let x : p ⁻¹' {A.o} := arbitrary _
  obtain ⟨y,hy,_⟩ := (Nat.card_eq_two_iff' x).mp (two _)
  have hm (i : Bool) : A.o ∈ A.U i := by
    cases i
    · exact (A.inside A.middle).1
    · exact (A.inside A.middle).2
  choose f hf using fun i ↦ sectionExists hp (A.op i) (A.contract i) (hm i) x
  choose g hg using fun i ↦ sectionExists hp (A.op i) (A.contract i) (hm i) y
  refine ⟨⟨⟨f,(hf _).trans (hf _).symm⟩,⟨g,(hg _).trans (hg _).symm⟩,?_⟩⟩
  intro i b hb h
  have := A.contract i
  have hi : IsPreconnected (A.U i) := isPreconnected_iff_preconnectedSpace.mpr inferInstance
  have eq := (f i).extend hp (g i) hi (subset_inter (Subset.refl _) (Subset.refl _)) hb h (hm i)
  exact hy (Subtype.ext ((hg i).symm.trans (eq.symm.trans (hf i))))
omit [TopologicalSpace B] [TopologicalSpace X] in
lemma dichotomy (two : ∀ b, card (p ⁻¹' {b}) = 2) {x y z : X}
    (h : p y = p x) (h' : p z = p x) (ne : y ≠ z) : x = y ∨ x = z := by
  by_cases e : x = y
  · exact Or.inl e
  let a : p ⁻¹' {p x} := ⟨y,h⟩
  have b : (⟨x,rfl⟩ : p ⁻¹' {p x}) ≠ a := fun t ↦ e (congrArg Subtype.val t)
  have c : (⟨z,h'⟩ : p ⁻¹' {p x}) ≠ a := fun t ↦ ne (congrArg Subtype.val t.symm)
  exact Or.inr (congrArg Subtype.val (((Nat.card_eq_two_iff' a).mp (two _)).unique b c))
variable (P : Labels A p) (Q : Labels A q)
def send (i : Bool) (x : X) : Y :=
  if x = (P.a.piece i).s (p x) then (Q.a.piece i).s (p x) else (Q.b.piece i).s (p x)
lemma send_proj (i : Bool) (x : X) (hx : p x ∈ A.U i) :
    q (send P Q i x) = p x := by
  unfold send
  split
  · exact (Q.a.piece i).pr _ hx
  · exact (Q.b.piece i).pr _ hx
lemma home (two : ∀ b, card (p ⁻¹' {b}) = 2) (i : Bool) (x : X) (hx : p x ∈ A.U i) :
    send Q P i (send P Q i x) = x := by
  have ha := (P.a.piece i).pr _ hx
  have hb := (P.b.piece i).pr _ hx
  rw [send]
  rw [send_proj P Q i x hx]
  by_cases e : x = (P.a.piece i).s (p x)
  · rw [show send P Q i x = (Q.a.piece i).s (p x) from ite_eq_left e, ite_eq_left rfl]
    exact e.symm
  · rw [show send P Q i x = (Q.b.piece i).s (p x) from ite_eq_right e, ite_eq_right (Q.apart i _ hx).symm]
    exact ((dichotomy two ha hb (P.apart i _ hx)).resolve_left e).symm
lemma cont_send (hp : IsCoveringMap p) (i : Bool) :
    ContinuousOn (send P Q i) (p ⁻¹' A.U i) := by
  let U := p ⁻¹' A.U i
  let r : ↥U → B := fun x ↦ p x.val
  have hc : Continuous r := hp.continuous.comp continuous_subtypeVal
  have hr : ∀ x : U, r x ∈ A.U i := fun x ↦ x.property
  have hl := (P.a.piece i).c.comp_continuous hc hr
  have he : p ∘ (Subtype.val : U → X) = p ∘ ((P.a.piece i).s ∘ r) :=
    funext fun x ↦ ((P.a.piece i).pr _ (hr x)).symm
  have hop := hp.isLocalHomeomorph.isLocallyInjective.isOpen_eqLocus continuous_subtypeVal hl he
  have hcl := hp.isSeparatedMap.isClosed_eqLocus continuous_subtypeVal hl he
  have ha := (Q.a.piece i).c.comp_continuous hc hr
  have hb := (Q.b.piece i).c.comp_continuous hc hr
  rw [continuousOn_iff_continuous_domRestrict]
  let D : Set ↥U := {z | z.val = (P.a.piece i).s (r z)}
  have h₁ : ContinuousOn (U.domRestrict (send P Q i)) D := ha.continuousOn.congr
    (fun _ hx ↦ ite_eq_left hx)
  have h₂ : ContinuousOn (U.domRestrict (send P Q i)) Dᶜ := hb.continuousOn.congr
    (fun _ hx ↦ ite_eq_right hx)
  have h := h₁.union_of_isOpen h₂ hop hcl.isOpen_compl
  rwa [union_compl_self,continuousOn_univ] at h
end
section
variable (P : Labels A p) (Q : Labels A q)
lemma Labels.other (L : Labels A p) (two : ∀ b, card (p ⁻¹' {b}) = 2)
    (z : B) (h : z ∈ A.U false ∩ A.U true)
    (ne : (L.a.piece false).s z ≠ (L.a.piece true).s z) :
    (L.a.piece false).s z = (L.b.piece true).s z ∧
    (L.b.piece false).s z = (L.a.piece true).s z := by
  have a := (L.a.piece false).pr _ h.1
  have b := (L.b.piece false).pr _ h.1
  have c := (L.a.piece true).pr _ h.2
  have d := (L.b.piece true).pr _ h.2
  exact ⟨(dichotomy two (c.trans a.symm) (d.trans a.symm) (L.apart true _ h.2)).resolve_left ne,
    ((dichotomy two (a.trans c.symm) (b.trans c.symm) (L.apart false _ h.1)).resolve_left ne.symm).symm⟩
lemma coherent (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (two : ∀ b, card (p ⁻¹' {b}) = 2) (two' : ∀ b, card (q ⁻¹' {b}) = 2)
    (ht : Twists A p) (ht' : Twists A q) (x : X) (h : p x ∈ A.U false ∩ A.U true) :
    send P Q false x = send P Q true x := by
  have ep := P.a.overlap hp ht _ h
  have eq := Q.a.overlap hq ht' _ h
  unfold send
  by_cases hc : p x ∈ A.core
  · rw [ep.mpr hc,eq.mpr hc,(Q.b.overlap hq ht' _ h).mpr hc]
  obtain ⟨_,hb⟩ := P.other two _ h (mt ep.mp hc)
  obtain ⟨u,v⟩ := Q.other two' _ h (mt eq.mp hc)
  rw [u,v]
  rcases dichotomy two ((P.a.piece false).pr _ h.1) ((P.b.piece false).pr _ h.1)
      (P.apart false _ h.1) with e|e
  · rw [ite_eq_left e,ite_eq_right (show x ≠ _ from fun he ↦ hc (ep.mp (e.symm.trans he)))]
  · rw [ite_eq_right (show x ≠ _ from fun he ↦ hc (ep.mp (he.symm.trans (e.trans hb)))),
      ite_eq_left (e.trans hb)]
def glue (x : X) : Y := if p x ∈ A.U false then send P Q false x else send P Q true x
lemma glue_proj (x : X) : q (glue P Q x) = p x := by
  unfold glue
  split
  · exact send_proj P Q _ _ (by assumption)
  · exact send_proj P Q _ _ ((A.both _).resolve_left (by assumption))
lemma glue_home (two : ∀ b, card (p ⁻¹' {b}) = 2) (x : X) :
    glue Q P (glue P Q x) = x := by
  rw [glue,glue_proj P Q,glue]
  split
  · exact home P Q two _ _ (by assumption)
  · exact home P Q two _ _ ((A.both _).resolve_left (by assumption))
lemma glue_cont (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (two : ∀ b, card (p ⁻¹' {b}) = 2) (two' : ∀ b, card (q ⁻¹' {b}) = 2)
    (ht : Twists A p) (ht' : Twists A q) : Continuous (glue P Q) := by
  have hu : ContinuousOn (glue P Q) (p ⁻¹' A.U false) :=
    (cont_send P Q hp false).congr (fun _ h ↦ ite_eq_left h)
  have hv : ContinuousOn (glue P Q) (p ⁻¹' A.U true) := by
    refine (cont_send P Q hp true).congr ?_
    intro x h
    unfold glue
    split
    · exact coherent P Q hp hq two two' ht ht' _ ⟨by assumption,h⟩
    · rfl
  exact continuousOn_univ.mp ((hu.union_of_isOpen hv ((A.op _).preimage hp.continuous)
    ((A.op _).preimage hp.continuous)).mono fun x _ ↦ A.both (p x))
lemma matching [LocallyPathConnectedSpace B] (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (two : ∀ b, card (p ⁻¹' {b}) = 2) (two' : ∀ b, card (q ⁻¹' {b}) = 2)
    (ht : Twists A p) (ht' : Twists A q) :
    ∃ E : X ≃ₜ Y, ∀ x, q (E x) = p x := by
  obtain ⟨L⟩ := labels A hp two
  obtain ⟨K⟩ := labels A hq two'
  exact ⟨⟨⟨glue L K,glue K L,glue_home L K two,glue_home K L two'⟩,
    glue_cont L K hp hq two two' ht ht',glue_cont K L hq hp two' two ht' ht⟩,
    glue_proj L K⟩
end
end
end Slit
namespace Pillow
section
open Set MatchBoundary
namespace Transverse
def radial (d : I) (z : Circle) : J :=
  ⟨d.val * x z,by
    have h : (d.val * x z)^2 ≤ 1 := by
      rw [mul_pow]
      exact (mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [d.prop.1,d.prop.2])).trans
        (by nlinarith [circle z,sq_nonneg (y z)])
    constructor <;> nlinarith⟩
def arc (b : Bool) (d : I) (z : Circle) : Circle :=
  angle ((sign b).val * sqrt (1-(d.val * y z)^2)) (d.val * y z) (by
    have h : (d.val * y z)^2 ≤ 1 := by
      rw [mul_pow]
      exact (mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [d.prop.1,d.prop.2])).trans
        (by nlinarith [circle z,sq_nonneg (x z)])
    rw [mul_pow,(abs_one _).mp (sign_abs b), sq_sqrt (sub_nonneg.mpr h)]
    ring)
lemma arc_cont (b : Bool) : Continuous fun p : I × Circle => arc b p.1 p.2 := by
  apply subtype_mk
  change Continuous (fun p : I × Circle => Complex.equivRealProdCLM.symm
    ((sign b).val * sqrt (1-(p.1.val * y p.2)^2),p.1.val * y p.2))
  unfold y
  fun_prop
def contour (b : Bool) : C(I × Circle,Solid) :=
  ⟨fun p => axes.symm (middle,radial p.1 p.2,arc b p.1 p.2),
    axes.symm.continuous.comp (continuous_const.prodMk
      ((show Continuous (fun p : I × Circle => radial p.1 p.2) by
        unfold radial x; fun_prop).prodMk (arc_cont b)))⟩
lemma base (b : Bool) (z : Circle) : proj (contour b (0,z)) = (middle,foot b) := by
  have hr : radial 0 z = middle := Subtype.ext (zero_mul _)
  have ha : arc b 0 z = PiHandle.roundCircle (tip b) := by
    apply eq_angle
    · rw [tip_x]
      change (sign b).val * sqrt (1-((0 : ℝ)*y z)^2) = _
      simp
    · rw [tip_y]
      exact zero_mul _
  change proj (axes.symm (middle,radial 0 z,arc b 0 z)) = _
  rw [proj_axes,hr,ha,tip_fold]
lemma opposite (b : Bool) (d : I) (z : Circle) :
    contour b (d,-z) = flip (contour b (d,z)) := by
  have hr : radial d (-z) = neg (radial d z) := by
    apply Subtype.ext
    change d.val * x (-z) = -(d.val * x z)
    simp [x]
  have ha : arc b d (-z) = (arc b d z)⁻¹ := by
    apply eq_angle
    · rw [x_inv]
      change (sign b).val * sqrt (1-(d.val*y (-z))^2) =
        (sign b).val * sqrt (1-(d.val*y z)^2)
      simp [y]
    · rw [y_inv]
      change d.val * y (-z) = -(d.val * y z)
      simp [y]
  change axes.symm (middle,radial d (-z),arc b d (-z)) =
    flip (axes.symm (middle,radial d z,arc b d z))
  rw [flip_axes,hr,ha]
lemma regular (b : Bool) (d : I) (hd : d ≠ 0) (z : Circle) :
    proj (contour b (d,z)) ∉ branch := by
  change proj (axes.symm (middle,radial d z,arc b d z)) ∉ branch
  rw [proj_axes]
  intro h
  have dn : d.val ≠ 0 := fun e => hd (Subtype.ext e)
  obtain ⟨hx,hy⟩ := (raw_branch (radial d z).val (arc b d z)).mp h
  have h1 := (mul_eq_zero.mp (show d.val * x z = 0 from hx)).resolve_left dn
  have h2 := (mul_eq_zero.mp (show d.val * y z = 0 from hy)).resolve_left dn
  have := circle z
  simp [h1,h2] at this
lemma small (b : Bool) (N : Set Ball) (ho : IsOpen N) (hw : (middle,foot b) ∈ N) :
    ∃ d : I, d ≠ 0 ∧ ∀ z, proj (contour b (d,z)) ∈ N := by
  have sub : ({0} : Set I) ×ˢ (univ : Set Circle) ⊆ (proj.comp (contour b)) ⁻¹' N := by
    rintro ⟨d,z⟩ ⟨hd,-⟩
    change d = 0 at hd
    change proj (contour b (d,z)) ∈ N
    rwa [hd,base]
  obtain ⟨U,V,hU,-,hu,hv,h⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    (ho.preimage (proj.comp (contour b)).continuous) sub
  have ex : ∃ d ∈ U, d ≠ (0 : I) := by
    by_contra! hn
    have eq : U = {0} := Subset.antisymm (fun d hd => hn d hd) hu
    have hc : IsClopen U := ⟨eq.symm ▸ isClosed_singleton,hU⟩
    have h1 : (1 : I) ∈ U := (hc.eq_univ ⟨_,hu rfl⟩).symm ▸ mem_univ _
    exact one_ne_zero (hn 1 h1)
  obtain ⟨d,hd,he⟩ := ex
  exact ⟨d,he,fun z => h ⟨hd,hv (mem_univ z)⟩⟩
end Transverse
end
section
open Set MatchBoundary Transverse
lemma noSection (b : Bool) (N : Set Ball) (ho : IsOpen N) (hw : (middle,foot b) ∈ N)
    (s : C(↥(N ∩ branchᶜ),Solid)) (hs : ∀ v, proj (s v) = v.val) : False := by
  obtain ⟨d,hd,hn⟩ := small b N ho hw
  let a : C(Circle,Solid) := ⟨fun z => contour b (d,z),by fun_prop⟩
  let g : C(Circle,↥(N ∩ branchᶜ)) :=
    ⟨fun z => ⟨proj (a z),hn z,regular b d hd z⟩,by fun_prop⟩
  have he (z : Circle) : proj (s (g z)) = proj (a z) := hs _
  have op (z : Circle) : a (-z) = flip (a z) := opposite b d z
  have eq (z : Circle) : g (-z) = g z := Subtype.ext (by
    change proj (a (-z)) = proj (a z)
    rw [op,proj_flip])
  have start : ∃ z, s (g z) = a z := by
    rcases (proj_eq _ _).mp (he 1) with h|h
    · exact ⟨1,h⟩
    · exact ⟨-1,by rw [eq,h,op]⟩
  obtain ⟨z,hz⟩ := start
  let A : C(Circle,↥(proj ⁻¹' branchᶜ)) :=
    ⟨fun w => ⟨a w,regular b d hd w⟩,a.continuous.subtype_mk _⟩
  let S : C(Circle,↥(proj ⁻¹' branchᶜ)) :=
    ⟨fun w => ⟨s (g w),show proj (s (g w)) ∉ branch by rw [he]; exact regular b d hd w⟩,
      (s.continuous.comp g.continuous).subtype_mk _⟩
  have e := double.sheets.eq_of_comp_eq S.continuous A.continuous
    (funext fun w => Subtype.ext (he w)) z (Subtype.ext hz)
  have h : s (g (-z)) = a (-z) := congrArg Subtype.val (congrFun e (-z))
  rw [eq,hz,op] at h
  exact regular b d hd z ((branch_iff (a z)).mpr h)
end
end Pillow
namespace DetectCover
abbrev Deck := Multiplicative (ZMod 2)
end DetectCover
namespace DetectBoundary
section
open LensTower.Cyclic hiding Deck
open Set DetectCover MatchBoundary PiHandle Path.Homotopic.Quotient
variable {Y Z T : Type} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace T]
lemma loop_test (m : C(Z,Y)) (o : Z) (hm : IsCoveringMap (rangeFactorization m))
    (p : Path (rangeFactorization m o) (rangeFactorization m o)) :
    FundamentalGroup.fromPath (mk (p.map (incl (range m)).continuous)) ∈ tests m o := by
  let l := hm.liftPath p.toContinuousMap o p.source
  let a : Path o (l 1) := ⟨l, hm.liftPath_zero _ _ _, rfl⟩
  have he (t : I) : m (a t) = (p t).val :=
    congrArg Subtype.val (congrFun (hm.liftPath_lifts p.toContinuousMap o p.source) t)
  have h : m (l 1) = m o := (he 1).trans (congrArg Subtype.val p.target)
  refine ⟨l 1, h, a, ?_⟩
  change mk (a.map m.continuous) =
    mk ((p.map (incl (range m)).continuous).cast rfl h)
  exact congrArg mk (Path.ext (funext he))
lemma coordinate [PathConnectedSpace Y] [PathConnectedSpace Z]
    (m : C(Z,Y)) (o : Z) (hm : IsCoveringMap (rangeFactorization m))
    (χ : FundamentalGroup Y (m o) →* Deck)
    (hχ : ∀ γ ∈ tests m o, χ γ = 1) :
    ∃ d : ↥(range m) → Deck, ∀ {x y : ↥(range m)} (p : Path x y),
      d y = d x * wt χ (mk (p.map (incl (range m)).continuous)) := by
  let := isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_range m.continuous)
  let r (x : ↥(range m)) := somePath (rangeFactorization m o) x
  let i := incl (range m)
  let d (x : ↥(range m)) := wt χ (mk ((r x).map i.continuous))
  refine ⟨d, ?_⟩
  intro x y p
  have h := hχ _ (loop_test m o hm (((r x).trans p).trans (r y).symm))
  have he : wt χ (mk ((((r x).trans p).trans (r y).symm).map i.continuous)) = 1 := by
    erw [wt_loop]
    exact h
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm, mk_trans, mk_trans,
    mk_symm, wt_trans, wt_trans] at he
  apply mul_right_cancel (b := wt χ (symm (mk ((r y).map i.continuous))))
  change wt χ (mk ((r y).map i.continuous)) * _ =
    wt χ (mk ((r x).map i.continuous)) * wt χ (mk (p.map i.continuous)) * _
  rw [he, ← wt_trans, trans_symm, wt_refl]
lemma move [PathConnectedSpace Y] {b : Y} (χ : FundamentalGroup Y b →* Deck)
    {f g : C(T,Y)} (H : f.Homotopy g) (d : T → Deck)
    (hd : ∀ {x y : T} (p : Path x y), d y = d x * wt χ (mk (p.map f.continuous))) :
    ∃ e : T → Deck, ∀ {x y : T} (p : Path x y), e y = e x * wt χ (mk (p.map g.continuous)) := by
  refine ⟨fun t => d t * wt χ (mk (H.evalAt t)), ?_⟩
  intro x y p
  have h := congrArg (wt χ) (Path.Homotopic.Quotient.eq.mpr
    (Path.Homotopic.map_trans_evalAt H p))
  rw [mk_trans, mk_trans, wt_trans, wt_trans] at h
  dsimp only
  rw [hd p, mul_assoc, h, mul_assoc]
variable {W : Type} [TopologicalSpace W] {U V : Set W} [PathConnectedSpace ↥U]
abbrev punctured (U V : Set W) := (Subtype.val : U → W) ⁻¹' V
lemma overlap_coordinates [PathConnectedSpace Z]
    (m : C(Z,↥U)) (o : Z) (hm : IsCoveringMap (rangeFactorization m))
    (r : C(↥(punctured U V), ↥(range m)))
    (H : ((incl (range m)).comp r).Homotopic (incl (punctured U V)))
    (χ : FundamentalGroup ↥U (m o) →* Deck)
    (hχ : ∀ γ ∈ tests m o, χ γ = 1) : Nonempty (Coordinates χ V) := by
  classical
  obtain ⟨d,hd⟩ := coordinate m o hm χ hχ
  obtain ⟨e,he⟩ := move χ H.some (d ∘ r) (fun p => hd (p.map r.continuous))
  let off (x : U) := if hx : x ∈ punctured U V then e ⟨x,hx⟩ else 1
  refine ⟨off, ?_⟩
  intro x y p hp
  have hx : x ∈ punctured U V := by simpa [punctured] using hp 0
  have hy : y ∈ punctured U V := by simpa [punctured] using hp 1
  let q : Path (⟨x,hx⟩ : ↥(punctured U V)) ⟨y,hy⟩ :=
    { toFun := fun t => ⟨p t,hp t⟩
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
  simp only [off, dite_eq_left hx, dite_eq_left hy]
  exact he q
lemma detect_local [SimplyConnectedSpace W] [PathConnectedSpace Z]
    [LocallyPathConnectedSpace ↥U] (hu : IsOpen U) (hv : IsOpen V)
    (cover : ∀ w, w ∈ U ∨ w ∈ V) (charts : LocalCharts ↥U)
    (m : C(Z,↥U)) (o : Z) (hm : IsCoveringMap (rangeFactorization m))
    (r : C(↥(punctured U V), ↥(range m)))
    (H : ((incl (range m)).comp r).Homotopic (incl (punctured U V))) :
    Detects m o := by
  intro χ hχ γ
  obtain ⟨c⟩ := overlap_coordinates m o hm r H χ hχ
  have hker := c.ker (c.isCovering hu hv cover (coveringOfCharts χ charts))
  exact hker (show γ ∈ (FundamentalGroup.map (incl U) (m o)).ker from
    (Subsingleton.elim _ _ : FundamentalGroup.map (incl U) (m o) γ = 1))
end
section
open LensTower.Cyclic (LocalCharts)
section
open Set MatchBoundary PiHandle DetectCover
variable {X Z W : Type} [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace W]
lemma boundary_cover (p : C(X,W)) (hp : IsCoveringMap p)
    (two : ∀ x, card (p ⁻¹' {x}) = 2) (i : C(Z,X)) (hi : IsEmbedding i)
    (m : C(Z,W)) (h : p.comp i = m) (pair : ∀ z, ∃ w ≠ z, m w = m z) :
    IsCoveringMap (rangeFactorization m) := by
  subst m
  let S := range (p.comp i)
  let j : Z → p ⁻¹' S := fun z => ⟨i z,z,rfl⟩
  have hj : IsEmbedding j := hi.codRestrict (p ⁻¹' S) (fun z => ⟨z,rfl⟩)
  have hs : Surjective j := by
    rintro ⟨x,z,hz⟩
    obtain ⟨w,hw,hwz⟩ := pair z
    let a : p ⁻¹' {p x} := ⟨i z,hz⟩
    let b : p ⁻¹' {p x} := ⟨i w,hwz.trans hz⟩
    let c : p ⁻¹' {p x} := ⟨x,rfl⟩
    have hba : b ≠ a := fun e => hw (hi.injective (congrArg Subtype.val e))
    by_cases hca : c = a
    · exact ⟨z,Subtype.ext (congrArg (Subtype.val : (p ⁻¹' {p x}) → X) hca.symm)⟩
    · have hbc := ((Nat.card_eq_two_iff' a).mp (two _)).unique hba hca
      exact ⟨w,Subtype.ext (congrArg (Subtype.val : (p ⁻¹' {p x}) → X) hbc)⟩
  exact (hp.restrictPreimage S).comp_homeomorph (hj.toHomeomorphOfSurjective hs)
lemma cut_cover [CompactSpace Z] [T2Space X] (f : C(X,W)) (U : Set W)
    (hf : Double f U) (i : C(Z,X)) (hi : Injective i)
    (m : C(Z,W)) (h : f.comp i = m)
    (pair : ∀ z, ∃ w ≠ z, cut m U w = cut m U z) :
    IsCoveringMap (rangeFactorization (cut m U)) := by
  refine boundary_cover _ hf.sheets hf.two (liftMark f U i m h) ?_ _ (marked_cut f U i m h) pair
  apply IsEmbedding.of_comp (liftMark f U i m h).continuous continuous_subtypeVal
  exact (i.continuous.isClosedEmbedding hi).isEmbedding.comp IsEmbedding.subtypeVal
lemma of_double [CompactSpace Z] [LocallyPathConnectedSpace Z] [T2Space X]
    [SimplyConnectedSpace W] (f : C(X,W)) (U : Set W) (hu : IsOpen U)
    (hf : Double f U) (i : C(Z,X)) (hi : Injective i)
    (m : C(Z,W)) (h : f.comp i = m) (hz : PreconnectedSpace ↥(m ⁻¹' U))
    (o : ↥(m ⁻¹' U)) (pair : ∀ z, ∃ w ≠ z, cut m U w = cut m U z)
    (charts : LocalCharts ↥U) (V : Set W) (hv : IsOpen V)
    (cover : ∀ w, w ∈ U ∨ w ∈ V)
    (r : C(↥(punctured U V), ↥(range (cut m U))))
    (H : ((incl (range (cut m U))).comp r).Homotopic (incl (punctured U V))) :
    Detects (cut m U) o := by
  let := hf.path
  let := hf.localPath
  have hs : Surjective (cut f U) := by
    intro x
    obtain ⟨a⟩ := (Nat.card_pos_iff.mp (show 0 < card (cut f U ⁻¹' {x}) by
      rw [hf.two]; decide)).1
    exact ⟨a.val,a.prop⟩
  let := hs.pathConnectedSpace (cut f U).continuous
  let := (hf.sheets.isQuotientMap hs).locallyPathConnectedSpace
  let := (hu.preimage m.continuous).locallyPathConnectedSpace
  let : ConnectedSpace ↥(m ⁻¹' U) := { toPreconnectedSpace := hz, toNonempty := ⟨o⟩ }
  let : PathConnectedSpace ↥(m ⁻¹' U) := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  exact detect_local hu hv cover charts (cut m U) o (cut_cover f U hf i hi m h pair) r H
end
section
open Set MatchBoundary PiHandle DetectCover CapHomology CapHomology.RealHandle
open LensTower (L9)
open scoped LensTower
variable {Y : Type} [TopologicalSpace Y] (p : C(L9,Y)) (D : Set Y)
  {P : Dual.Polar} {j : C(S1 × S1, ↥(p ⁻¹' D))} (F : Dual.Filling P j)
  (hF : ∀ x, F.i x = x.val)
include hF in
lemma at_seam (s t : S1) (r : I) :
    p (F.a ((0,P.q (s,r)),t)) ∈ D ↔ r = 1 := by
  constructor
  · intro h
    let x : ↥(p ⁻¹' D) := ⟨F.a ((0,P.q (s,r)),t),h⟩
    exact ((F.seam x s t r).mp (hF x)).2
  · rintro rfl
    rw [← F.along, hF]
    exact (j (s,t)).prop
include hF in
lemma outside_interior (z : S1 × S1) : p (j z).val ∉ interior D := by
  obtain ⟨s,t⟩ := z
  let g : C(I,Y) := ⟨fun r => p (F.a ((0,P.q (s,r)),t)),
    p.continuous.comp (F.a.continuous.comp ((continuous_const.prodMk
      (P.q.continuous.comp (continuous_const.prodMk continuous_id))).prodMk continuous_const))⟩
  intro h
  have hm : (1 : I) ∈ g ⁻¹' interior D := by
    change p (F.a ((0,P.q (s,1)),t)) ∈ interior D
    rwa [← F.along,hF]
  have he : g ⁻¹' interior D = {1} := by
    ext u
    exact ⟨fun hu => (at_seam p D F hF s t u).mp (interior_subset hu),
      fun hu => (show u = 1 from hu).symm ▸ hm⟩
  have hc : IsClopen (g ⁻¹' interior D) :=
    ⟨he.symm ▸ isClosed_singleton, isOpen_interior.preimage g.continuous⟩
  have h0 : (0 : I) ∈ g ⁻¹' interior D := (hc.eq_univ ⟨_,hm⟩).symm ▸ mem_univ _
  exact zero_ne_one ((at_seam p D F hF s t 0).mp (interior_subset h0))
include hF in
lemma in_marking (hop : IsOpenMap p) (x : ↥(p ⁻¹' D)) :
    x ∈ range j ↔ p x.val ∉ interior D := by
  constructor
  · rintro ⟨z,rfl⟩
    exact outside_interior p D F hF z
  · intro hn
    have hx : x.val ∈ range F.a := by
      by_contra hx
      have ho := hop _ (isCompact_range F.a.continuous).isClosed.isOpen_compl
      have sub : p '' (range F.a)ᶜ ⊆ D := by
        rintro _ ⟨v,hv,rfl⟩
        rcases F.cover v with ⟨w,rfl⟩ | h
        · rw [hF]
          exact w.prop
        · exact (hv h).elim
      exact hn ((interior_maximal sub ho) ⟨_,hx,rfl⟩)
    obtain ⟨⟨⟨k,d⟩,t⟩,he⟩ := hx
    obtain ⟨⟨s,r⟩,rfl⟩ := P.onto d
    rw [Subsingleton.elim k 0] at he
    exact ⟨(s,t),((F.seam x s t r).mp ((hF x).trans he.symm)).1.symm⟩
include hF in
lemma pair_filling (hop : IsOpenMap p) (U : Set ↥D) (hf : Double (cut p D) U)
    (m : C(S1 × S1,↥D)) (h : (cut p D).comp j = m) :
    ∀ z, ∃ w ≠ z, cut m U w = cut m U z := by
  subst m
  intro z
  let u := cut ((cut p D).comp j) U z
  let a : cut (cut p D) U ⁻¹' {u} := ⟨⟨j z.val,z.prop⟩,rfl⟩
  obtain ⟨b,hb,-⟩ := (Nat.card_eq_two_iff' a).mp (hf.two u)
  have he : cut p D b.val.val = cut p D (j z.val) := congrArg Subtype.val
    (show cut (cut p D) U b.val = u from b.prop)
  have hx : p b.val.val.val = p (j z.val).val := congrArg Subtype.val he
  have hm : b.val.val ∈ range j := (in_marking p D F hF hop _).mpr
    (hx.symm ▸ outside_interior p D F hF z.val)
  obtain ⟨w,hw⟩ := hm
  refine ⟨⟨w,show cut p D (j w) ∈ U from hw.symm ▸ b.val.prop⟩,?_,?_⟩
  · intro e
    apply hb
    exact Subtype.ext (Subtype.ext (hw.symm.trans (congrArg j (congrArg Subtype.val e))))
  · exact Subtype.ext ((congrArg (cut p D) hw).trans he)
include hF in
lemma of_filling [SimplyConnectedSpace ↥D] (hop : IsOpenMap p)
    (U : Set ↥D) (hu : IsOpen U) (hf : Double (cut p D) U)
    (m : C(S1 × S1,↥D)) (h : (cut p D).comp j = m) (hz : PreconnectedSpace ↥(m ⁻¹' U))
    (o : ↥(m ⁻¹' U)) (charts : LocalCharts ↥U) (V : Set ↥D) (hv : IsOpen V)
    (cover : ∀ w, w ∈ U ∨ w ∈ V)
    (r : C(↥(punctured U V), ↥(range (cut m U))))
    (H : ((incl (range (cut m U))).comp r).Homotopic (incl (punctured U V))) :
    Detects (cut m U) o := by
  let _ : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨by simp⟩
  let := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) S1
  exact of_double _ U hu hf j (Dual.torus_inj F) m h hz o
    (pair_filling p D F hF hop U hf m h) charts V hv cover r H
end
end
end DetectBoundary
namespace Chiral.SmoothData
section
open SphereBand BandCharts ChiralBand Set MatchBoundary
variable (R : SmoothData)
lemma box_data :
    Convex ℝ (box R.a) ∧ IsCompact (box R.a) ∧ (interior (box R.a)).Nonempty := by
  refine ⟨((convex_Icc _ _).prod (convex_Icc _ _)).prod (convex_Icc _ _),
    (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc,((1/2,1/2),0),?_⟩
  simp only [box,interior_prod_eq,interior_Icc,mem_prod,mem_Ioo]
  constructor
  · constructor <;> constructor <;> linarith [R.ha]
  · exact ⟨neg_lt_zero.mpr R.ha,R.ha⟩
lemma ball_away : R.ball ⊆ (interior R.exterior)ᶜ := by
  obtain ⟨c,k,n⟩ := box_data R
  have he : closure (interior (box R.a)) = box R.a :=
    (c.closure_interior_eq_closure_of_nonempty_interior n).trans k.isClosed.closure_eq
  have hc : ContinuousOn R.e (closure (interior (box R.a))) := by
    rw [he]
    exact R.e.continuousOn.mono R.source
  have hs : R.e '' interior (box R.a) ⊆ interior R.region :=
    interior_maximal (image_mono interior_subset)
      (R.e.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans R.source))
  have hi := hc.image_closure.trans (closure_mono hs)
  rw [he] at hi
  rw [exterior, interior_compl, compl_compl]
  exact (image_mono hi).trans (image_closure_subset_closure_image OnePoint.continuous_coe)
lemma rim_marked {j : C(S1 × S1, ↥(R.left ⁻¹' R.exterior))}
    (F : Dual.Filling Dual.standard j) (hF : ∀ x, F.i x = x.val)
    (m : C(S1 × S1, ↥R.exterior)) (h : (cut R.left R.exterior).comp j = m) :
    (Subtype.val : R.exterior → Space) ⁻¹' R.ball ⊆ range m := by
  intro y hy
  obtain ⟨x,hx⟩ := R.before.1.surjective y.val
  let v : ↥(R.left ⁻¹' R.exterior) := ⟨x,show R.left x ∈ R.exterior from
    (show R.left x = y.val from hx).symm ▸ y.prop⟩
  have hv : R.left v.val = y.val := hx
  have hj : v ∈ range j := (DetectBoundary.in_marking _ _ F hF R.before.2.1 v).mpr
    (by rw [hv]; exact R.ball_away hy)
  obtain ⟨z,hz⟩ := hj
  refine ⟨z,?_⟩
  rw [← h,ContinuousMap.comp_apply,hz]
  exact Subtype.ext hv
end
section
open SphereBand BandCharts ChiralBand Set Metric
abbrev Solid := ↥(Metric.closedBall (0 : A) 1)
def origin : Solid := ⟨0,mem_closedBall_self zero_le_one⟩
variable (R : SmoothData)
lemma roundModel : ∃ e : ↥R.ball ≃ₜ Solid,
    ∀ z : ↥R.ball, z.val ∈ R.exterior ↔ ‖(e z).val‖ = 1 := by
  obtain ⟨c,k,n⟩ := box_data R
  obtain ⟨g,_,hg,hf⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall c n k.isBounded
  rw [k.isClosed.closure_eq] at hg
  let f : ↥(box R.a) ≃ₜ Solid := (g.image _).trans (Homeomorph.setCongr hg)
  let u : ↥(box R.a) ≃ₜ ↥R.region :=
    R.e.homeomorphOfImageSubsetSource R.source rfl
  let v : ↥R.region ≃ₜ ↥R.ball := OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage _
  let e := u.trans v
  refine ⟨e.symm.trans f,fun z ↦ ?_⟩
  obtain ⟨p,rfl⟩ := e.surjective z
  change (e p).val ∈ R.exterior ↔ ‖(f (e.symm (e p))).val‖ = 1
  rw [e.symm_apply_apply]
  change (↑(R.e p.val) : Space) ∉ (↑) '' interior (R.e '' box R.a) ↔ ‖g p.val‖ = 1
  rw [OnePoint.coe_injective.mem_set_image,chart_interior R.source p.property,
    ← mem_sphere_zero_iff_norm, ← hf, g.injective.mem_set_image,
    k.isClosed.frontier_eq,mem_sdiff]
  exact ⟨fun h ↦ ⟨p.property,h⟩,fun h ↦ h.2⟩
def round : ↥R.ball ≃ₜ Solid := R.roundModel.choose
lemma round_rim (z : R.ball) : z.val ∈ R.exterior ↔ ‖(R.round z).val‖ = 1 :=
  R.roundModel.choose_spec z
def center : Space := (R.round.symm origin).val
lemma center_out : R.center ∉ R.exterior := by
  unfold center
  rw [R.round_rim,R.round.apply_symm_apply]
  simp [origin]
def puncture (x : Space) : ↥({x}ᶜ : Set Space) ≃ₜ E3 := by
  have : Fact (finrank ℝ (CapHomology.SphereCuts.R 4) = 3+1) :=
    ⟨by simp [CapHomology.SphereCuts.R]⟩
  exact (toSphere.subtype (show
    ∀ y, y ∈ ({x}ᶜ : Set Space) ↔ toSphere y ∈ ({toSphere x}ᶜ : Set _)
    from fun _ => toSphere.injective.ne_iff.symm)).trans (CapHomology.SphereCuts.chart 3 (toSphere x))
end
end Chiral.SmoothData
namespace DetectBoundary
open LensTower.Cyclic (LocalCharts)
open Set Metric DetectCover
variable {M W E : Type} [TopologicalSpace M] [TopologicalSpace W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set W}
lemma charts_of_retract [LocallyPathConnectedSpace ↥U] (hu : IsOpen U)
    (e : M ≃ₜ E) (r : C(M,W)) (s : C(W,M)) (h : LeftInverse r s) :
    LocalCharts ↥U := by
  let i : C(↥U,E) := ⟨fun x => e (s x.val),by fun_prop⟩
  let f : C(E,W) := ⟨fun z => r (e.symm z),by fun_prop⟩
  have hi (x : U) : f (i x) = x.val := by
    change r (e.symm (e (s x.val))) = x.val
    rw [e.symm_apply_apply, h x.val]
  intro x
  obtain ⟨d,hd,hsub⟩ := Metric.isOpen_iff.mp (hu.preimage f.continuous) (i x)
    (show f (i x) ∈ U from (hi x).symm ▸ x.prop)
  let D := ball (i x) d
  let := Metric.contractibleSpace_ball (x := i x) hd
  let g : C(↥D,↥U) := ⟨fun z => ⟨f z.val, hsub z.prop⟩,
    (f.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  let S := i ⁻¹' D
  have hx : x ∈ S := mem_ball_self hd
  refine ⟨pathComponentIn S x, (isOpen_ball.preimage i.continuous).pathComponentIn x,
    mem_pathComponentIn_self hx, isPathConnected_pathComponentIn hx, ?_⟩
  intro a b p q hp hq
  have hp' (t) : i (p t) ∈ D := show p t ∈ S from pathComponentIn_subset (hp t)
  have hq' (t) : i (q t) ∈ D := show q t ∈ S from pathComponentIn_subset (hq t)
  let a' : D := ⟨i a, by simpa using hp' 0⟩
  let b' : D := ⟨i b, by simpa using hp' 1⟩
  let lift (u : Path a b) (hu' : ∀ t, i (u t) ∈ D) : Path a' b' :=
    { toFun := fun t => ⟨i (u t),hu' t⟩
      source' := Subtype.ext (congrArg i u.source)
      target' := Subtype.ext (congrArg i u.target) }
  have ha : a = g a' := Subtype.ext (hi a).symm
  have hb : b = g b' := Subtype.ext (hi b).symm
  have hl (u : Path a b) (hu' : ∀ t, i (u t) ∈ D) :
      ((lift u hu').map g.continuous).cast ha hb = u :=
    Path.ext (funext fun t => Subtype.ext (hi (u t)))
  have hm := ((SimplyConnectedSpace.paths_homotopic (lift p hp') (lift q hq')).map g).pathCast ha hb
  rwa [hl, hl] at hm
end DetectBoundary
namespace Chiral.SmoothData
open SphereBand BandCharts ChiralBand Set Metric NormedSpace
open scoped Classical
variable (R : SmoothData)
abbrev P := ↥({R.center}ᶜ : Set Space)
def sec : C(↥R.exterior, R.P) :=
  ⟨fun z ↦ ⟨z.val,show z.val ≠ R.center from fun h ↦ R.center_out (h ▸ z.property)⟩,
    continuous_subtypeVal.subtype_mk _⟩
def core : Set R.P := Subtype.val ⁻¹' R.ball
def v (x : R.core) : A := (R.round ⟨x.val.val,x.property⟩).val
lemma vn (x : R.core) : R.v x ≠ 0 := by
  intro e
  have eq : R.round ⟨x.val.val,x.property⟩ = origin := Subtype.ext e
  have h := R.round.symm_apply_eq.mpr eq.symm
  exact x.val.property (congrArg Subtype.val h.symm)
lemma vc : Continuous R.v := by
  unfold v
  fun_prop
def unit (x : R.core) : Solid :=
  ⟨normalize (R.v x),mem_closedBall_zero_iff.mpr (norm_normalize (R.vn x)).le⟩
lemma uc : Continuous R.unit := by
  apply subtype_mk
  unfold NormedSpace.normalize
  exact (R.vc.norm.inv₀ fun x ↦ norm_ne_zero_iff.mpr (R.vn x)).smul R.vc
def proj (x : R.core) : Space := (R.round.symm (R.unit x)).val
lemma proj_in (x : R.core) : R.proj x ∈ R.exterior := by
  unfold proj
  rw [R.round_rim,R.round.apply_symm_apply]
  exact norm_normalize (R.vn x)
lemma proj_fixed (x : R.core) (hx : x.val.val ∈ R.exterior) : R.proj x = x.val.val := by
  have h : R.unit x = R.round ⟨x.val.val,x.property⟩ :=
    Subtype.ext (normalize_eq_self_of_norm_eq_one ((R.round_rim ⟨_,x.property⟩).mp hx))
  unfold proj
  rw [h,R.round.symm_apply_apply]
def extend (x : R.P) : Space := if h : x ∈ R.core then R.proj ⟨x,h⟩ else x.val
lemma extend_fixed (x : R.P) (h : x.val ∈ R.exterior) : R.extend x = x.val := by
  unfold extend
  split
  · exact R.proj_fixed _ h
  · rfl
lemma extend_in (x : R.P) : R.extend x ∈ R.exterior := by
  unfold extend
  split
  · exact R.proj_in _
  · have h : x.val ∈ R.ball ∪ R.exterior := by rw [R.covers]; trivial
    exact h.resolve_left (by assumption)
lemma extend_cont : Continuous R.extend := by
  have h₁ : ContinuousOn R.extend R.core := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : R.core.domRestrict R.extend = R.proj :=
      funext fun x ↦ dite_eq_left x.property
    rw [he]
    exact continuous_subtypeVal.comp (R.round.symm.continuous.comp R.uc)
  have h₂ : ContinuousOn R.extend (Subtype.val ⁻¹' R.exterior) :=
    continuous_subtypeVal.continuousOn.congr fun x hx ↦ R.extend_fixed x hx
  have hc := h₁.union_of_isClosed h₂ (R.closedBall.preimage continuous_subtypeVal)
    (R.closedExterior.preimage continuous_subtypeVal)
  unfold core at hc
  rw [← preimage_union,R.covers,preimage_univ,continuousOn_univ] at hc
  exact hc
def radial : C(R.P, ↥R.exterior) :=
  ⟨fun x ↦ ⟨R.extend x,R.extend_in x⟩, R.extend_cont.subtype_mk _⟩
lemma retract : LeftInverse R.radial R.sec :=
  fun z ↦ Subtype.ext (R.extend_fixed _ z.property)
lemma exterior_contractible : ContractibleSpace ↥R.exterior := by
  have : ContractibleSpace R.P := (puncture R.center).contractibleSpace
  have h := ((id_nullhomotopic R.P).comp_left R.sec).comp_right R.radial
  have he : R.radial.comp ((idMap R.P).comp R.sec) = idMap _ :=
    map_ext R.retract
  rw [he] at h
  exact (contractible_iff_id_nullhomotopic _).mpr h
lemma exterior_locally : LocallyPathConnectedSpace ↥R.exterior := by
  have : LocallyPathConnectedSpace R.P := (puncture R.center).symm.isQuotientMap.locallyPathConnectedSpace
  have hq : IsQuotientMap R.radial := by
    refine ⟨.of_isOpen_preimage_iff_isOpen fun s ↦ ⟨?_,fun h ↦ h.preimage R.radial.continuous⟩,
      R.retract.surjective⟩
    intro h
    have ht := h.preimage R.sec.continuous
    rwa [← preimage_comp,R.retract.comp_eq_id,preimage_id] at ht
  exact hq.locallyPathConnectedSpace
end Chiral.SmoothData
namespace DetectBoundary
section
open Set MatchBoundary PiHandle
variable {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace W]
lemma local_cover [LocallyPathConnectedSpace W] {p : X → W} (hp : IsCoveringMap p) :
    LocallyPathConnectedSpace X := by
  apply locallyPathConnectedSpace_iff_isOpen_pathComponentIn.mpr
  intro x S hS
  rw [isOpen_iff_forall_mem_open]
  intro y hy
  obtain ⟨e,hey,_⟩ := hp.isLocalHomeomorph y
  let := e.open_target.locallyPathConnectedSpace
  let := e.toHomeomorphSourceTarget.symm.isQuotientMap.locallyPathConnectedSpace
  let D := (Subtype.val : e.source → X) ⁻¹' S
  let a : e.source := ⟨y,hey⟩
  have ha : a ∈ D := show y ∈ S from pathComponentIn_subset hy
  refine ⟨Subtype.val '' pathComponentIn D a, ?_,
    e.open_source.isOpenMap_subtypeVal _ ((hS.preimage continuous_subtypeVal).pathComponentIn a),
    ⟨a,mem_pathComponentIn_self ha,rfl⟩⟩
  rintro _ ⟨b,hb,rfl⟩
  have j : JoinedIn D a b := hb
  exact JoinedIn.trans hy ((j.map continuous_subtypeVal.continuousOn).mono (image_preimage_subset _ _))
lemma reaches [ConnectedSpace W] [LocallyPathConnectedSpace W] {U V : Set W}
    (hu : IsOpen U) (hv : IsOpen V) (cover : ∀ w, w ∈ U ∨ w ∈ V)
    (m : C(Z,↥U)) (o : Z) (r : C(↥(punctured U V), ↥(range m)))
    (H : ((incl (range m)).comp r).Homotopic (incl (punctured U V)))
    (x : U) : ∃ z, Joined x (m z) := by
  by_cases hit : ∃ y, y ∈ pathComponentIn U x.val ∧ y ∈ V
  · obtain ⟨y,hy,hv'⟩ := hit
    let a : ↥(punctured U V) := ⟨⟨y,pathComponentIn_subset hy⟩,hv'⟩
    obtain ⟨z,hz⟩ := (r a).prop
    refine ⟨z,?_⟩
    rw [hz]
    have hxy : Joined x a.val := (joinedIn_iff_joined x.prop a.val.prop).mp hy
    exact hxy.trans ⟨(H.some.evalAt a).symm⟩
  · have hc : IsClosed (pathComponentIn U x.val) := by
      rw [← isOpen_compl_iff,isOpen_iff_forall_mem_open]
      intro y hy
      rcases cover y with h | h
      · refine ⟨pathComponentIn U y,?_,hu.pathComponentIn y,mem_pathComponentIn_self h⟩
        exact fun _ hz hz' => hy (JoinedIn.trans hz' (JoinedIn.symm hz))
      · exact ⟨V,fun z hz hz' => hit ⟨z,hz',hz⟩,hv,h⟩
    have he := (show IsClopen (pathComponentIn U x.val) from ⟨hc,hu.pathComponentIn _⟩).eq_univ
      ⟨x.val,mem_pathComponentIn_self x.prop⟩
    exact ⟨o,(joinedIn_iff_joined x.prop (m o).prop).mp (by change (m o).val ∈ pathComponentIn U x.val; rw [he]; trivial)⟩
lemma lift_connected [PathConnectedSpace Z] (p : C(X,Y)) (hp : IsCoveringMap p)
    (i : C(Z,X)) (m : C(Z,Y)) (sat : ∀ x, p x ∈ range m → x ∈ range i)
    (reach : ∀ x : Y, ∃ z, Joined x (m z)) : PathConnectedSpace X := by
  have conn (x : X) : ∃ z, Joined x (i z) := by
    obtain ⟨z,⟨a⟩⟩ := reach (p x)
    let l := hp.liftPath a.toContinuousMap x a.source
    have he : p (l 1) = m z := (congrFun (hp.liftPath_lifts a.toContinuousMap x a.source) 1).trans a.target
    obtain ⟨w,hw⟩ := sat _ ⟨z,he.symm⟩
    exact ⟨w,⟨⟨l,hp.liftPath_zero _ _ _,hw.symm⟩⟩⟩
  refine ⟨⟨i (arbitrary Z)⟩, fun x y => ?_⟩
  obtain ⟨z,hz⟩ := conn x
  obtain ⟨w,hw⟩ := conn y
  exact hz.trans (((PathConnectedSpace.joined z w).map i.continuous).trans hw.symm)
end
section
open Chiral SphereBand Set MatchBoundary CapHomology
open LensTower (L9)
open scoped LensTower
lemma swap_range {X : Type} [TopologicalSpace X] (k : C(S1 × S1,X)) :
    range k = range (Dual.swap k) := by
  ext x
  exact ⟨fun ⟨z,hz⟩ => ⟨z.swap,hz⟩,fun ⟨z,hz⟩ => ⟨z.swap,hz⟩⟩
lemma paths_of_htpy (R : SmoothData) (p : C(L9,Space)) (A : Set Space)
    (hp : IsDouble A p) (reg : ∀ b : R.exterior, b ∈ R.regular ↔ b.val ∉ A)
    {j : C(S1 × S1, ↥(p ⁻¹' R.exterior))}
    (F : Dual.Filling Dual.standard j) (hF : ∀ x, F.i x = x.val)
    (i : C(S1 × S1, ↥(p ⁻¹' R.exterior))) (hi : range i = range j)
    (m : C(S1 × S1, ↥R.exterior)) (h : (cut p R.exterior).comp i = m)
    (hz : PreconnectedSpace ↥(m ⁻¹' R.regular)) (o : ↥(m ⁻¹' R.regular))
    (near : ((Subtype.val : R.exterior → Space) ⁻¹' R.ball ⊆ range m) →
      ∃ V : Set ↥R.exterior, IsOpen V ∧ (∀ w, w ∈ R.regular ∨ w ∈ V) ∧
      ∃ r : C(↥(punctured R.regular V), ↥(range (cut m R.regular))),
        ((PiHandle.incl (range (cut m R.regular))).comp r).Homotopic
          (PiHandle.incl (punctured R.regular V))) :
    PathConnectedSpace ↥(cut p R.exterior ⁻¹' R.regular) ∧
    LocallyPathConnectedSpace ↥(cut p R.exterior ⁻¹' R.regular) := by
  let := R.exterior_contractible
  let := R.exterior_locally
  let := R.openRegular.locallyPathConnectedSpace
  have hc : IsCoveringMap (cut (cut p R.exterior) R.regular) :=
    IsCoveringMapOn.isCoveringMap_restrictPreimage _
      ((hp.2.2.1.restrictPreimage _).mono fun b hb => (reg b).mp hb)
  refine ⟨?_,local_cover hc⟩
  let _ : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨by simp⟩
  let := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) S1
  let := (R.openRegular.preimage m.continuous).locallyPathConnectedSpace
  let : ConnectedSpace ↥(m ⁻¹' R.regular) := { toPreconnectedSpace := hz, toNonempty := ⟨o⟩ }
  let : PathConnectedSpace ↥(m ⁻¹' R.regular) := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  have hj (x : ↥(p ⁻¹' R.exterior)) : x ∈ range i ↔ p x.val ∉ interior R.exterior :=
    hi.symm ▸ in_marking _ _ F hF hp.2.1 x
  have rim : (Subtype.val : R.exterior → Space) ⁻¹' R.ball ⊆ range m := by
    intro y hy
    obtain ⟨w,hw⟩ := hp.1.surjective y.val
    let a : ↥(p ⁻¹' R.exterior) := ⟨w,show p w ∈ R.exterior from hw.symm ▸ y.prop⟩
    have ha : p a.val = y.val := hw
    obtain ⟨z,hz⟩ := (hj a).mpr (by rw [ha]; exact R.ball_away hy)
    exact ⟨z,by rw [← h,ContinuousMap.comp_apply,hz]; exact Subtype.ext ha⟩
  obtain ⟨V,hv,cover,r,H⟩ := near rim
  apply lift_connected _ hc (liftMark _ _ i m h) (cut m R.regular) _
    (reaches R.openRegular hv cover _ o r H)
  rintro x ⟨z,hz⟩
  have he := congrArg Subtype.val hz
  have ht' : p (i z.val).val = p x.val.val :=
    congrArg Subtype.val ((congr_fun h z.val).trans he)
  have hx := (hj _).mp (mem_range_self (f := i) z.val)
  obtain ⟨w,hw⟩ := (hj x.val).mpr (by rw [← ht']; exact hx)
  have hwm : m w ∈ R.regular := by
    rw [← h,ContinuousMap.comp_apply,hw]
    exact x.prop
  exact ⟨⟨w,hwm⟩,Subtype.ext hw⟩
end
end DetectBoundary
namespace Pillow
open CapHomology.RealHandle
namespace Stretch
open Set
def clamp (u t : ℝ) := max (-u) (min t u)
lemma clamp_mono (u : ℝ) : Monotone (clamp u) :=
  fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)
lemma rest_mono (u : ℝ) : Monotone (fun t => t - clamp u t) := by
  intro x y h
  unfold clamp
  simp only [max_def,min_def]
  split_ifs <;> linarith
def trans (a u t : ℝ) :=
  (clamp u t + u) / (2*u) + (t - clamp u t) * (a/(1-u))
lemma trans_mono {a u : ℝ} (ha : 0 < a) (hu : 0 < u) (hu' : u < 1) :
    StrictMono (trans a u) := by
  intro x y h
  have h₁ := clamp_mono u h.le
  have h₂ : x - clamp u x ≤ y - clamp u y := rest_mono u h.le
  have h₃ : 0 < a/(1-u) := div_pos ha (by linarith)
  have h₄ : 0 < 2*u := by positivity
  unfold trans
  rcases h₁.eq_or_lt with h' | h'
  · rw [h']
    exact add_lt_add_right (mul_lt_mul_of_pos_right (by linarith) h₃) _
  · exact add_lt_add_of_lt_of_le (div_lt_div_of_pos_right (by linarith) h₄)
      (mul_le_mul_of_nonneg_right h₂ h₃.le)
lemma trans_first {a u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    trans a u (-1) = -a := by
  rw [trans,clamp,min_eq_left (by linarith),max_eq_left (by linarith)]
  field_simp [show 1-u ≠ 0 by linarith]
  ring
lemma trans_last {a u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    trans a u 1 = 1+a := by
  rw [trans,clamp,min_eq_right hu'.le,max_eq_right (by linarith)]
  field_simp [show 1-u ≠ 0 by linarith]
  ring
lemma trans_lo {a u : ℝ} (hu : 0 < u) : trans a u (-u) = 0 := by
  rw [trans,clamp,min_eq_left (by linarith),max_self]
  ring
lemma trans_hi {a u : ℝ} (hu : 0 < u) : trans a u u = 1 := by
  rw [trans,clamp,min_self,max_eq_right (by linarith)]
  field_simp
  ring
lemma trans_cont (a u : ℝ) : Continuous (trans a u) := by
  unfold trans clamp
  fun_prop
lemma onto {f : ℝ → ℝ} (hc : Continuous f) {a b : ℝ}
    (h : f (-1) = a) (h' : f 1 = b) (v : ℝ) (hv : v ∈ Icc a b) :
    ∃ t : J, f t.val = v := by
  rw [← h,← h'] at hv
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc (show (-1:ℝ) ≤ 1 by norm_num) hc.continuousOn hv
  exact ⟨⟨t,ht⟩,e⟩
lemma inside {f : ℝ → ℝ} (hm : StrictMono f) {a b : ℝ}
    (h : f (-1) = a) (h' : f 1 = b) (t : J) :
    f t.val ∈ Ioo a b ↔ |t.val| ≠ 1 := by
  rw [← h,← h',mem_Ioo,hm.lt_iff_lt,hm.lt_iff_lt]
  have he := abs_le.mpr t.property
  exact (abs_lt.symm).trans ⟨fun hx => hx.ne,fun hn => lt_of_le_of_ne he hn⟩
lemma within {f : ℝ → ℝ} (hm : StrictMono f) {a b : ℝ}
    (h : f (-1) = a) (h' : f 1 = b) (t : J) :
    f t.val ∈ Icc a b := by
  rw [← h,← h']
  exact ⟨hm.monotone t.property.1,hm.monotone t.property.2⟩
end Stretch
section
open Set Chiral SphereBand BandCharts ChiralBand
def along (x : ℝ) := (1+x)/2
def height (a x : ℝ) := a*x
lemma along_mono : StrictMono along := by
  intro x y h
  unfold along
  linarith
lemma height_mono {a : ℝ} (ha : 0 < a) : StrictMono (height a) :=
  fun _ _ h => mul_lt_mul_of_pos_left h ha
lemma along_first : along (-1) = 0 := by norm_num [along]
lemma along_last : along 1 = 1 := by norm_num [along]
lemma height_first (a : ℝ) : height a (-1) = -a := by simp [height]
lemma height_last (a : ℝ) : height a 1 = a := by simp [height]
variable (R : SmoothData)
def coords (p : Ball) : A :=
  ((along p.1.val, Stretch.trans R.a c (cart p.2).1.val),height R.a (cart p.2).2.val)
lemma coords_mem (p : Ball) : coords R p ∈ box R.a :=
  ⟨⟨Stretch.within along_mono along_first along_last p.1,
    Stretch.within (Stretch.trans_mono R.ha c_pos c_lt) (Stretch.trans_first c_pos c_lt)
      (Stretch.trans_last c_pos c_lt) (cart p.2).1⟩,
    Stretch.within (height_mono R.ha) (height_first _) (height_last _) (cart p.2).2⟩
def packBox : C(Ball,↥(box R.a)) := by
  have := Stretch.trans_cont R.a c
  refine ⟨fun z => ⟨coords R z,coords_mem R z⟩,?_⟩
  unfold coords along height
  fun_prop
lemma pack_bij : Bijective (packBox R) := by
  constructor
  · intro p q h
    have e : coords R p = coords R q := congrArg Subtype.val h
    simp only [coords,Prod.mk.injEq] at e
    exact Prod.ext (Subtype.ext (along_mono.injective e.1.1))
      (cart.injective (Prod.ext
        (Subtype.ext ((Stretch.trans_mono R.ha c_pos c_lt).injective e.1.2))
        (Subtype.ext ((height_mono R.ha).injective e.2))))
  · rintro ⟨⟨⟨x,y⟩,z⟩,h⟩
    obtain ⟨u,hu⟩ := Stretch.onto (show Continuous along by unfold along; fun_prop)
      along_first along_last x h.1.1
    obtain ⟨v,hv⟩ := Stretch.onto (Stretch.trans_cont R.a c)
      (Stretch.trans_first c_pos c_lt) (Stretch.trans_last c_pos c_lt) y h.1.2
    obtain ⟨w,hw⟩ := Stretch.onto (show Continuous (height R.a) by unfold height; fun_prop)
      (height_first _) (height_last _) z h.2
    refine ⟨(u,cart.symm (v,w)),Subtype.ext ?_⟩
    change coords R (u,cart.symm (v,w)) = ((x,y),z)
    simp only [coords,cart.apply_symm_apply,hu,hv,hw]
def toBox : Ball ≃ₜ ↥(box R.a) :=
  (Equiv.ofBijective (packBox R) (pack_bij R)).toHomeomorphOfContinuousClosed
    (packBox R).continuous (packBox R).continuous.isClosedMap
def chart : Ball ≃ₜ ↥R.ball :=
  let u : ↥(box R.a) ≃ₜ ↥R.region := R.e.homeomorphOfImageSubsetSource R.source rfl
  let v : ↥R.region ≃ₜ ↥R.ball := OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage _
  ((toBox R).trans u).trans v
lemma chart_apply (p : Ball) : (chart R p).val = (↑(R.e (coords R p)) : SphereBand.Space) := rfl
lemma cart_edge (w : PlaneDisk) :
    ‖w.val‖ = 1 ↔ |(cart w).1.val| = 1 ∨ |(cart w).2.val| = 1 := by
  rw [← cart_norm]
  obtain ⟨d,h⟩ := square.surjective (cart w)
  rw [← h]
  exact square_edge d
lemma chart_wall (p : Ball) : (chart R p).val ∈ R.exterior ↔ p ∈ wall := by
  change (↑(R.e (coords R p)) : SphereBand.Space) ∉ (↑) '' interior (R.e '' box R.a) ↔
    |p.1.val| = 1 ∨ ‖p.2.val‖ = 1
  rw [OnePoint.coe_injective.mem_set_image,chart_interior R.source (coords_mem R p),cart_edge]
  simp only [box,interior_prod_eq,interior_Icc,mem_prod,coords]
  rw [Stretch.inside along_mono along_first along_last,
    Stretch.inside (Stretch.trans_mono R.ha c_pos c_lt) (Stretch.trans_first c_pos c_lt)
      (Stretch.trans_last c_pos c_lt),
    Stretch.inside (height_mono R.ha) (height_first _) (height_last _)]
  tauto
def bit (b : Bool) : ℝ := if b then 1 else 0
lemma bit_mem (b : Bool) : bit b ∈ ({0,1} : Set ℝ) := by cases b <;> simp [bit]
lemma bits (x : ℝ) (hx : x ∈ ({0,1} : Set ℝ)) : ∃ b, bit b = x := by
  rcases hx with (h|h)
  · exact ⟨false,h.symm⟩
  · exact ⟨true,(show x = 1 from h).symm⟩
lemma coords_line (b : Bool) (u : J) : coords R (line b u) = ((along u.val,bit b),0) := by
  have h := cart_foot b
  have h₁ : (cart (foot b)).1.val = c*(sign b).val := congrArg Prod.fst h
  have h₂ : (cart (foot b)).2.val = 0 := congrArg Prod.snd h
  change ((along u.val,Stretch.trans R.a c (cart (foot b)).1.val),
    R.a * (cart (foot b)).2.val) = _
  rw [h₁,h₂,mul_zero]
  cases b <;> simp [sign,bit,Stretch.trans_lo c_pos,Stretch.trans_hi c_pos]
lemma chart_line (b : Bool) (u : J) :
    (chart R (line b u)).val = (↑(R.b (along u.val,bit b)) : SphereBand.Space) := by
  let p := (along u.val,bit b)
  have hp : p ∈ attachingEdges :=
    ⟨Stretch.within along_mono along_first along_last u,bit_mem b⟩
  have he : (widen R.ha).symm (p,0) = (p,0) :=
    Prod.ext (Prod.ext (compress_edge R.a p hp) rfl) rfl
  rw [chart_apply,coords_line]
  exact congrArg (fun z : E3 => (↑z : SphereBand.Space))
    ((congrArg R.e he.symm).trans (R.model p (edge_subset hp)))
lemma chart_branch (p : Ball) : (chart R p).val ∈ includeSet R.K ↔ p ∈ branch := by
  constructor
  · intro h
    have hr : (chart R p).val ∈ includeSet (R.e '' box R.a) ∩ includeSet R.K :=
      ⟨(chart R p).property,h⟩
    unfold includeSet at hr
    rw [← Set.image_inter OnePoint.coe_injective,R.k_in] at hr
    obtain ⟨_,⟨⟨x,y⟩,hp,rfl⟩,he⟩ := hr
    obtain ⟨b,hb⟩ := bits y hp.2
    obtain ⟨u,hu⟩ := Stretch.onto (show Continuous along by unfold along; fun_prop)
      along_first along_last x hp.1
    have eq : line b u = p := by
      apply (chart R).injective
      apply Subtype.ext
      rw [chart_line,hu,hb]
      exact he
    rw [← eq,line_union]
    cases b
    · exact Or.inl ⟨u,rfl⟩
    · exact Or.inr ⟨u,rfl⟩
  · have line_mem (b : Bool) (u : J) : (chart R (line b u)).val ∈ includeSet R.K := by
      rw [chart_line]
      have hp : (along u.val,bit b) ∈ attachingEdges :=
        ⟨Stretch.within along_mono along_first along_last u,bit_mem b⟩
      have h : R.b (along u.val,bit b) ∈ R.e '' box R.a ∩ R.K := by
        rw [R.k_in]
        exact mem_image_of_mem _ hp
      exact mem_image_of_mem _ h.2
    rw [line_union]
    rintro (⟨u,rfl⟩|⟨u,rfl⟩) <;> exact line_mem _ _
end
end Pillow
namespace Chiral.SmoothData
open SphereBand LensTower MatchBoundary Set
open DetectBoundary
variable (R : SmoothData)
structure Slices where
  front : R.MarkedBox (includeSet R.K)
  back : R.MarkedBox (includeSet R.J)
  seam : ∀ z : Pillow.Torus, back.e (Pillow.boundary z.swap) = front.e (Pillow.boundary z)
  initial : Pillow.Slice (front.q R.left)
  finalSlice : Pillow.Slice (back.q R.right)
namespace Slices
variable {R : SmoothData} (S : Slices R)
def F : R.TorusBox R.left := (S.front.sliced R.left R.before S.initial).choose
def G : R.TorusBox R.right := (S.back.sliced R.right R.after S.finalSlice).choose
def m : C(Pillow.Torus, ↥R.exterior) := (cut R.left R.exterior).comp S.F.j
def k : C(Pillow.Torus, ↥(R.right ⁻¹' R.exterior)) := Dual.swap S.G.j
lemma projected (z : Pillow.Torus) :
    (S.m z).val = (S.front.e (Pillow.boundary z)).val :=
  (S.front.sliced R.left R.before S.initial).choose_spec (Pillow.rim z)
lemma common : (cut R.right R.exterior).comp S.k = S.m := by
  apply map_ext
  intro z
  apply Subtype.ext
  exact ((S.back.sliced R.right R.after S.finalSlice).choose_spec (Pillow.rim z.swap)).trans
    ((congrArg Subtype.val (S.seam z)).trans (S.projected z).symm)
lemma reg : S.m ⁻¹' R.regular = Pillow.boundary ⁻¹' Pillow.branchᶜ := by
  ext z
  change S.m z ∈ R.regular ↔ Pillow.boundary z ∉ Pillow.branch
  rw [R.regularLeft,S.projected,S.front.branches]
lemma paths : PathConnectedSpace ↥(S.m ⁻¹' R.regular) := by
  rw [S.reg]
  exact Pillow.boundaryPaths
end Slices
end Chiral.SmoothData
namespace Pillow
section
open CapHomology.RealHandle
namespace Graph
lemma c_sq : c^2 = 1/2 := by unfold c; rw [scale_sq]; norm_num
lemma foot_re (b : Bool) : (foot b).val.re = c*(sign b).val := by
  cases b <;> simp [foot,sign,c]
lemma foot_im (b : Bool) : (foot b).val.im = 0 := rfl
lemma rim_second (s : S1) :
    (square (Dual.standard.q (s,1))).2.val = (unit (PiHandle.roundCircle s)).2 := by
  have h := square_apply (s,1)
  change plain (square (Dual.standard.q (s,1))) = (1 : ℝ) • unit (PiHandle.roundCircle s) at h
  rw [one_smul] at h
  exact congrArg Prod.snd h
lemma normalized (z : Circle) : (unit z).2 * ‖vec z‖ = y z := by
  change (‖vec z‖⁻¹ * y z) * ‖vec z‖ = y z
  rw [mul_right_comm,inv_mul_cancel₀ (vec_norm z),one_mul]
lemma norm_vec (z : Circle) : ‖vec z‖ = max |x z| |y z| := by
  rw [Prod.norm_def,norm_eq_abs,norm_eq_abs]
  rfl
lemma radius (r : I) (z : Circle) (he : r.val * scale (unit z).2 = c) :
    (r.val = |x z| ∧ c ≤ r.val) ∨ (r.val = c ∧ |x z| ≤ c) := by
  have h := congrArg (fun u : ℝ => u^2) he
  change (r.val * scale (unit z).2)^2 = c^2 at h
  rw [mul_pow,scale_sq,c_sq] at h
  have h' : r.val^2 * (‖vec z‖^2 + y z^2) = ‖vec z‖^2 := by
    rw [← normalized z,mul_pow]
    linear_combination 2 * ‖vec z‖^2 * h
  rw [norm_vec] at h'
  rcases le_total |y z| |x z| with hx|hy
  · rw [max_eq_left hx,sq_abs,circle,mul_one] at h'
    have e : r.val = |x z| := (sq_eq_sq₀ r.property.1 (abs_nonneg _)).mp
      (by rw [sq_abs,h'])
    have hi := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs,sq_abs] at hi
    exact Or.inl ⟨e,by nlinarith [c_sq,circle z,r.property.1,c_pos]⟩
  · rw [max_eq_right hy,sq_abs] at h'
    have hi := pow_le_pow_left₀ (abs_nonneg _) hy 2
    rw [sq_abs,sq_abs] at hi
    have hn : y z ^ 2 ≠ 0 := by nlinarith [circle z]
    have h2 : r.val^2 = 1/2 := mul_right_cancel₀ hn (by linarith)
    exact Or.inr ⟨(sq_eq_sq₀ r.property.1 c_pos.le).mp (h2.trans c_sq.symm),
      by nlinarith [c_pos,c_sq,circle z,sq_abs (x z),abs_nonneg (x z)]⟩
lemma outer (r : I) (d : ℝ) (z : Circle) (b : Bool)
    (he : r.val * (scale d * x z) = c * (sign b).val)
    (hi : r.val * (d * y z) = 0) :
    x z = (sign b).val ∧ y z = 0 ∧ r.val * scale d = c := by
  have hc := c_pos
  have hb := (abs_one _).mp (sign_abs b)
  have hn : c * (sign b).val ≠ 0 :=
    mul_ne_zero hc.ne' (by intro h; rw [h] at hb; norm_num at hb)
  have hr : r.val ≠ 0 := by intro h; rw [h,zero_mul] at he; exact hn he.symm
  have hy : y z = 0 := by
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left hr) with h|h
    · rw [h,show scale 0 = c from rfl,mul_left_comm] at he
      have ha := mul_left_cancel₀ hc.ne' he
      have he' : r.val ^ 2 * x z ^ 2 = 1 := by rw [← mul_pow,ha,hb]
      have hu : r.val ^ 2 ≤ 1 := by nlinarith [r.property.1,r.property.2]
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (x z)),circle z]
    · exact h
  have hx : x z ^ 2 = (sign b).val ^ 2 := by nlinarith [circle z]
  rw [← mul_assoc] at he
  have hq : r.val * scale d = c := by
    have hsq := congrArg (fun t : ℝ => t^2) he
    simp only [mul_pow,hx,hb,mul_one] at hsq
    rw [← mul_pow] at hsq
    exact (sq_eq_sq₀ (mul_nonneg r.property.1 (scale_pos _).le) hc.le).mp hsq
  rw [hq] at he
  exact ⟨mul_left_cancel₀ hc.ne' he,hy,hq⟩
lemma cone_re (p : wall) (r : I) :
    (cone (p,r)).2.val.re = r.val * p.val.2.val.re := by
  change (r.val • p.val.2.val).re = _
  rw [Complex.smul_re,smul_eq_mul]
lemma cone_im (p : wall) (r : I) :
    (cone (p,r)).2.val.im = r.val * p.val.2.val.im := by
  change (r.val • p.val.2.val).im = _
  rw [Complex.smul_im,smul_eq_mul]
lemma mark_re (s t : S1) :
    (mark (s,t)).val.2.val.re = scale (unit (PiHandle.roundCircle s)).2 *
      x (PiHandle.roundCircle t) := by
  rw [← rim_second]
  rfl
lemma mark_im (s t : S1) :
    (mark (s,t)).val.2.val.im = (unit (PiHandle.roundCircle s)).2 *
      y (PiHandle.roundCircle t) := by
  rw [← rim_second]
  rfl
lemma coordinates (b : Bool) (u : J) :
    ∃ (r : I) (z : Circle), r.val * scale (unit z).2 = c ∧
      (crossing b u).1.val = (sign b).val * r.val ∧
      (crossing b u).2.val.re = r.val * (c * x z) ∧ (crossing b u).2.val.im = 0 := by
  obtain ⟨⟨w,r⟩,h⟩ := cone_onto (line b u)
  obtain ⟨⟨s,t⟩,rfl⟩ := mark_onto w
  have he := congrArg (fun p : Ball => p.2.val.re) h
  have hi := congrArg (fun p : Ball => p.2.val.im) h
  change (cone (mark (s,t),r)).2.val.re = (foot b).val.re at he
  change (cone (mark (s,t),r)).2.val.im = (foot b).val.im at hi
  rw [cone_re,mark_re,foot_re] at he
  rw [cone_im,mark_im,foot_im] at hi
  obtain ⟨hx,hy,hs⟩ := outer r _ _ b he hi
  have ht := PiHandle.roundCircle.injective (eq_angle
    (hx.trans (tip_x b).symm) (hy.trans (tip_y b).symm))
  subst t
  have eq : crossing b u = cone (mark (tip b,s),r) := by
    change extend (line b u) = _
    rw [← h,extend_cone,rotate_mark]
    rfl
  refine ⟨r,PiHandle.roundCircle s,hs,?_⟩
  rw [eq,cone_re,cone_im,mark_re,mark_im,tip_unit]
  constructor
  · change r.val * (square (Dual.standard.q (tip b,1))).1.val = _
    rw [tip_square,mul_comm]
  · exact ⟨rfl,by simp⟩
def width (v : ℝ) := max c (sqrt (|v| / c))
lemma width_graph (b : Bool) (u : J) :
    |(crossing b u).2.val.re| ≤ c ∧ (crossing b u).2.val.im = 0 ∧
      (crossing b u).1.val = (sign b).val * width (crossing b u).2.val.re := by
  obtain ⟨r,z,h,hx,he,hi⟩ := coordinates b u
  have habs : |(crossing b u).2.val.re| = r.val * (c * |x z|) := by
    rw [he,abs_mul,abs_mul,abs_of_nonneg r.property.1,abs_of_nonneg c_pos.le]
  have hx1 : |x z| ≤ 1 := (Complex.abs_re_le_norm _).trans (Circle.norm_coe z).le
  have hc := c_pos
  refine ⟨?_,hi,?_⟩
  · rw [habs]
    exact (mul_le_of_le_one_left (mul_nonneg hc.le (abs_nonneg _)) r.property.2).trans
      (mul_le_of_le_one_right hc.le hx1)
  · have heq : width (crossing b u).2.val.re = r.val := by
      rw [width,habs,mul_left_comm,mul_div_cancel_left₀ _ hc.ne']
      rcases radius r z h with ⟨hr,ht⟩|⟨hr,ht⟩
      · rw [← hr,Real.sqrt_mul_self r.property.1,max_eq_right ht]
      · rw [hr,max_eq_left]
        exact (Real.sqrt_le_iff).mpr ⟨hc.le,by nlinarith⟩
    rw [heq,hx]
lemma covers_axis (b : Bool) (v : ℝ) (hv : |v| ≤ c) :
    ∃ u : J, (crossing b u).2.val.re = v := by
  let f (u : J) := (crossing b u).2.val.re
  have hf : Continuous f := by unfold f; fun_prop
  have hi : IsPreconnected (Set.range f) := by
    have : PreconnectedSpace ↥J := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    exact isPreconnected_range hf
  have h₁ : -c ∈ Set.range f := by
    refine ⟨sign false,?_⟩
    change (crossing b (sign false)).2.val.re = _
    rw [crossing_end]
    change (foot false).val.re = _
    rw [foot_re]
    exact mul_neg_one _
  have h₂ : c ∈ Set.range f := by
    refine ⟨sign true,?_⟩
    change (crossing b (sign true)).2.val.re = _
    rw [crossing_end]
    change (foot true).val.re = _
    rw [foot_re]
    exact mul_one _
  exact hi.ordConnected.out h₁ h₂ (abs_le.mp hv)
lemma graph (b : Bool) (p : Ball) :
    p ∈ Set.range (crossing b) ↔ |p.2.val.re| ≤ c ∧ p.2.val.im = 0 ∧
      p.1.val = (sign b).val * width p.2.val.re := by
  constructor
  · rintro ⟨u,rfl⟩
    exact width_graph b u
  · rintro ⟨hv,hi,he⟩
    obtain ⟨u,hu⟩ := covers_axis b _ hv
    obtain ⟨_,hi',he'⟩ := width_graph b u
    rw [hu] at he'
    exact ⟨u,Prod.ext (Subtype.ext (he'.trans he.symm))
      (Subtype.ext (Complex.ext hu (hi'.trans hi.symm)))⟩
end Graph
section
open Set Chiral SphereBand BandCharts ChiralBand
namespace Free
def onAxis (v : ℝ) (hv : |v| ≤ 1) : PlaneDisk := by
  refine ⟨⟨v,0⟩,mem_closedBall_zero_iff.mpr ?_⟩
  have h : ‖(⟨v,0⟩ : ℂ)‖^2 = v^2 := by rw [sq]; simp
  nlinarith [(abs_le.mp hv).1,(abs_le.mp hv).2]
lemma choose_sign (v : ℝ) : ∃ b, |v| * (sign b).val = v := by
  rcases le_total 0 v with h|h
  · exact ⟨true,by simp [sign,abs_of_nonneg h]⟩
  · exact ⟨false,by simp [sign,abs_of_nonpos h]⟩
lemma cart_onAxis (v : ℝ) (hv : |v| ≤ 1) : plain (cart (onAxis v hv)) = (v,0) := by
  obtain ⟨b,hb⟩ := choose_sign v
  let r : I := ⟨|v|,abs_nonneg _,hv⟩
  have h : asCore.symm (Ordinary.polar (tip b) r) = onAxis v hv := by
    apply Subtype.ext
    change Complex.orthonormalBasisOneI.repr.symm (|v| • (tip b).val) = _
    rw [map_smul]
    change |v| • (PiHandle.roundCircle (tip b) : ℂ) = _
    apply Complex.ext
    · rw [Complex.smul_re,smul_eq_mul]
      change |v| * x (PiHandle.roundCircle (tip b)) = v
      rw [tip_x,hb]
    · rw [Complex.smul_im,smul_eq_mul]
      change |v| * y (PiHandle.roundCircle (tip b)) = 0
      rw [tip_y,mul_zero]
  rw [← h,cart_polar]
  change |v| • unit (PiHandle.roundCircle (tip b)) = _
  rw [tip_unit]
  exact Prod.ext hb (mul_zero _)
lemma axis (w : PlaneDisk) (v : ℝ) :
    plain (cart w) = (v,0) ↔ w.val.re = v ∧ w.val.im = 0 := by
  constructor
  · intro h
    have hv : |v| ≤ 1 := by
      have e : (cart w).1.val = v := congrArg Prod.fst h
      exact e ▸ abs_le.mpr (cart w).1.property
    have he : w = onAxis v hv := cart.injective (plain_inj (h.trans (cart_onAxis v hv).symm))
    rw [he]
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,hi⟩
    have hv := (Complex.abs_re_le_norm w.val).trans (mem_closedBall_zero_iff.mp w.property)
    have he : w = onAxis w.val.re hv := Subtype.ext (Complex.ext rfl hi)
    exact (congrArg (fun z => plain (cart z)) he).trans (cart_onAxis _ _)
variable (R : SmoothData)
lemma band_coord (p : Ball) : (chart R p).val ∈ includeSet R.J ↔
    ∃ b : Bool, ∃ y ∈ Icc (0:ℝ) 1,
      coords R p = (widen R.ha).symm ((bit b,y),0) := by
  constructor
  · intro h
    have hr : (chart R p).val ∈ includeSet (R.e '' box R.a) ∩ includeSet R.J :=
      ⟨(chart R p).property,h⟩
    unfold includeSet at hr
    rw [← Set.image_inter OnePoint.coe_injective,R.j_in] at hr
    obtain ⟨_,⟨⟨x,y⟩,hp,rfl⟩,he⟩ := hr
    obtain ⟨b,hb⟩ := bits x hp.1
    refine ⟨b,y,hp.2,?_⟩
    rw [hb]
    have hs := free_subset hp
    apply R.e.injOn (R.source (coords_mem R p)) (R.source (inward R.ha hs).1)
    rw [R.model _ hs]
    exact OnePoint.coe_injective he.symm
  · rintro ⟨b,y,hy,h⟩
    have hp : (bit b,y) ∈ freeEdges := ⟨bit_mem b,hy⟩
    rw [chart_apply,h,R.model _ (free_subset hp)]
    have hx : R.b (bit b,y) ∈ R.e '' box R.a ∩ R.J := by
      rw [R.j_in]
      exact mem_image_of_mem _ hp
    exact mem_image_of_mem _ hx.2
lemma compressed (t y : ℝ) (b : Bool) :
    along t = compress R.a ((bit b,y),0) ↔
      t = (sign b).val * (1 / (1+2*R.a*bulge y)) := by
  have hn := bulge_nn y
  have ha := R.ha
  have hd : 1+2*R.a*bulge y ≠ 0 := by positivity
  cases b <;> simp only [along,compress,bit,sign,Bool.false_eq_true,ite_false,ite_true] <;>
    constructor <;> intro h <;> field_simp [hd] at h ⊢ <;> linarith
lemma trans_inside (v : ℝ) :
    Stretch.trans R.a c v ∈ Icc (0:ℝ) 1 ↔ |v| ≤ c := by
  have h := Stretch.trans_mono R.ha c_pos c_lt
  rw [mem_Icc,abs_le]
  exact and_congr
    ((show 0 ≤ Stretch.trans R.a c v ↔ Stretch.trans R.a c (-c) ≤ Stretch.trans R.a c v
      by rw [Stretch.trans_lo c_pos]).trans h.le_iff_le)
    ((show Stretch.trans R.a c v ≤ 1 ↔ Stretch.trans R.a c v ≤ Stretch.trans R.a c c
      by rw [Stretch.trans_hi c_pos]).trans h.le_iff_le)
lemma free (p : Ball) : (chart R p).val ∈ includeSet R.J ↔
    |p.2.val.re| ≤ c ∧ p.2.val.im = 0 ∧
      ∃ b : Bool, p.1.val = (sign b).val *
        (1/(1+2*R.a*bulge (Stretch.trans R.a c p.2.val.re))) := by
  rw [band_coord]
  constructor
  · rintro ⟨b,y,hy,h⟩
    have hz : R.a * (cart p.2).2.val = 0 := congrArg Prod.snd h
    have hzero := (mul_eq_zero.mp hz).resolve_left R.ha.ne'
    have he := (axis p.2 (cart p.2).1.val).mp (Prod.ext rfl hzero)
    have ht : Stretch.trans R.a c (cart p.2).1.val = y :=
      congrArg (fun z : A => z.1.2) h
    have hu : along p.1.val = compress R.a ((bit b,y),0) :=
      congrArg (fun z : A => z.1.1) h
    rw [he.1]
    refine ⟨(trans_inside R _).mp (ht.symm ▸ hy),he.2,b,?_⟩
    rw [ht]
    exact (compressed R _ _ _).mp hu
  · rintro ⟨hv,hi,b,h⟩
    have he := (axis p.2 p.2.val.re).mpr ⟨rfl,hi⟩
    have he₁ : (cart p.2).1.val = p.2.val.re := congrArg Prod.fst he
    have he₂ : (cart p.2).2.val = 0 := congrArg Prod.snd he
    refine ⟨b,_,(trans_inside R _).mpr hv,?_⟩
    refine Prod.ext (Prod.ext ((compressed R _ _ _).mpr h) ?_) ?_
    · exact congrArg (Stretch.trans R.a c) he₁
    · change R.a * (cart p.2).2.val = 0
      rw [he₂,mul_zero]
end Free
end
end
section
open Filter
namespace Adjust
open Stretch
def slope (a b : ℝ) : ℝ := 1 + (a-b)/(1-a)
def tailPart (a b t : ℝ) := (t - clamp a t) * slope a b
def shift (a b t : ℝ) := clamp a t * (b/a) + tailPart a b t
variable {a b : ℝ}
lemma slope_eq (he : a = 1 ↔ b = 1) :
    (1-a) * slope a b = 1-b := by
  by_cases h : a = 1
  · simp [h,he.mp h]
  · unfold slope
    field_simp [sub_ne_zero.mpr (Ne.symm h)]
    ring
lemma slope_pos (ha : a ≤ 1) (hb : b ≤ 1) (he : a = 1 ↔ b = 1) :
    0 < slope a b := by
  rcases ha.eq_or_lt with h | h
  · simp [slope,h]
  · have hh : b < 1 := lt_of_le_of_ne hb (he.not.mp h.ne)
    have h' := slope_eq he
    exact pos_of_mul_pos_right (h'.symm ▸ sub_pos.mpr hh) (sub_nonneg.mpr h.le)
lemma strict (ha : 0 < a ∧ a ≤ 1) (hb : 0 < b ∧ b ≤ 1) (he : a = 1 ↔ b = 1) :
    StrictMono (shift a b) := by
  intro x y h
  have h₁ := clamp_mono a h.le
  have h₂ : x - clamp a x ≤ y - clamp a y := rest_mono a h.le
  have h₃ := slope_pos ha.2 hb.2 he
  have h₄ := div_pos hb.1 ha.1
  unfold shift tailPart
  rcases h₁.eq_or_lt with e | e
  · rw [e]
    exact add_lt_add_right (mul_lt_mul_of_pos_right (by linarith) h₃) _
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right e h₄)
      (mul_le_mul_of_nonneg_right h₂ h₃.le)
lemma one (ha : 0 < a ∧ a ≤ 1) (he : a = 1 ↔ b = 1) :
    shift a b 1 = 1 := by
  rw [shift,tailPart,clamp,min_eq_right ha.2,max_eq_right (by linarith [ha.1]),slope_eq he]
  rw [mul_comm a,div_mul_cancel₀ _ ha.1.ne']
  ring
lemma neg_one (ha : 0 < a ∧ a ≤ 1) (he : a = 1 ↔ b = 1) :
    shift a b (-1) = -1 := by
  rw [shift,tailPart,clamp,min_eq_left (by linarith [ha.1]),
      max_eq_left (by linarith [ha.2]),show -1 - -a = -(1-a) by ring,neg_mul (1-a),slope_eq he,neg_mul]
  rw [mul_comm a,div_mul_cancel₀ _ ha.1.ne']
  ring
lemma at_mark (ha : 0 < a) (b : ℝ) (s : Bool) :
    shift a b ((sign s).val * a) = (sign s).val * b := by
  cases s
  · simp [sign,shift,tailPart,clamp,min_eq_left (by linarith : -a ≤ a)]
    field_simp
  · simp [sign,shift,tailPart,clamp,max_eq_right (by linarith : -a ≤ a)]
    field_simp
lemma tail_bound (ha : 0 < a ∧ a ≤ 1) (hb : 0 < b ∧ b ≤ 1) (he : a = 1 ↔ b = 1)
    (t : J) : ‖tailPart a b t.val‖ ≤ 1-b := by
  have hu : |t.val - clamp a t.val| ≤ 1-a := by
    have h0 := t.property.1
    have h1 := t.property.2
    have h2 := ha.1
    have h3 := ha.2
    rw [abs_le]
    simp only [clamp,max_def,min_def]
    split_ifs <;> constructor <;> linarith
  rw [norm_eq_abs,tailPart,abs_mul,abs_of_pos (slope_pos ha.2 hb.2 he),← slope_eq he]
  exact mul_le_mul_of_nonneg_right hu (slope_pos ha.2 hb.2 he).le
variable (f g : C(↥PlaneDisk,ℝ)) (hf : ∀ z, 0 < f z ∧ f z ≤ 1)
    (hg : ∀ z, 0 < g z ∧ g z ≤ 1) (he : ∀ z, f z = 1 ↔ g z = 1)
include hf hg he
lemma tail_cont : Continuous (fun p : Ball => tailPart (f p.2) (g p.2) p.1.val) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases h : f p.2 = 1
  · have hh := (he _).mp h
    have hz : tailPart (f p.2) (g p.2) p.1.val = 0 := by
      have ht := tail_bound (hf p.2) (hg p.2) (he p.2) p.1
      rw [hh,sub_self] at ht
      rw [hh]
      exact norm_eq_zero.mp (le_antisymm ht (norm_nonneg _))
    unfold ContinuousAt
    simp only [hz]
    apply squeeze_zero_norm (fun q : Ball => tail_bound (hf q.2) (hg q.2) (he q.2) q.1)
    have hc : Continuous (fun q : Ball => 1 - g q.2) := by fun_prop
    simpa [hh,ContinuousAt] using hc.continuousAt (x := p)
  · have h' : 1 - f p.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    unfold tailPart clamp slope
    fun_prop (disch := exact h')
lemma shift_cont : Continuous (fun p : Ball => shift (f p.2) (g p.2) p.1.val) := by
  unfold shift
  apply Continuous.add _ (tail_cont f g hf hg he)
  unfold clamp
  fun_prop (disch := exact fun p => (hf p.2).1.ne')
def mapBall : C(Ball,Ball) where
  toFun p := (⟨shift (f p.2) (g p.2) p.1.val,
    Stretch.within (strict (hf _) (hg _) (he _)) (neg_one (hf _) (he _))
    (one (hf _) (he _)) p.1⟩,p.2)
  continuous_toFun := ((shift_cont f g hf hg he).subtype_mk _).prodMk continuous_snd
lemma bijective : Bijective (mapBall f g hf hg he) := by
  constructor
  · rintro ⟨x,z⟩ ⟨y,w⟩ h
    have hw : z = w := congrArg Prod.snd h
    subst w
    have hxy : shift (f z) (g z) x.val = shift (f z) (g z) y.val :=
      congrArg (fun p : Ball => p.1.val) h
    exact Prod.ext (Subtype.ext ((strict (hf z) (hg z) (he z)).injective hxy)) rfl
  · rintro ⟨x,z⟩
    have hc : Continuous (shift (f z) (g z)) := by
      unfold shift tailPart clamp
      fun_prop
    obtain ⟨y,hy⟩ := Stretch.onto hc (neg_one (hf z) (he z))
      (one (hf z) (he z)) x.val x.property
    exact ⟨(y,z),Prod.ext (Subtype.ext hy) rfl⟩
end Adjust
end
section
open BandCharts
namespace Widths
open Stretch
def v (z : PlaneDisk) := clamp c z.val.re
def target (R : Chiral.SmoothData) (u : ℝ) :=
  1/(1+2*R.a*bulge (trans R.a c u))
lemma v_le (z : PlaneDisk) : |v z| ≤ c := by
  rw [abs_le]
  exact ⟨le_max_left _ _,max_le (by linarith [c_pos]) (min_le_right _ _)⟩
lemma width_bounds {u : ℝ} (hu : |u| ≤ c) : 0 < Graph.width u ∧ Graph.width u ≤ 1 :=
  ⟨lt_of_lt_of_le c_pos (le_max_left _ _),max_le c_lt.le
    ((Real.sqrt_le_iff).mpr ⟨by norm_num,by simpa using (div_le_one c_pos).mpr hu⟩)⟩
lemma width_one {u : ℝ} (_hu : |u| ≤ c) : Graph.width u = 1 ↔ |u| = c := by
  constructor
  · intro h
    have hs : sqrt (|u|/c) = 1 := by
      have ht : sqrt (|u|/c) ≤ 1 := (le_max_right _ _).trans h.le
      exact le_antisymm ht ((le_max_iff.mp h.ge).resolve_left (not_le.mpr c_lt))
    have hh := sq_sqrt (div_nonneg (abs_nonneg u) c_pos.le)
    rw [hs,one_pow] at hh
    exact (div_eq_one_iff_eq c_pos.ne').mp hh.symm
  · intro h
    unfold Graph.width
    rw [h,div_self c_pos.ne',Real.sqrt_one,max_eq_right c_lt.le]
variable (R : Chiral.SmoothData)
lemma denominator (u : ℝ) : 1 ≤ 1+2*R.a*bulge (trans R.a c u) := by
  have := R.ha
  have := bulge_nn (trans R.a c u)
  exact le_add_of_nonneg_right (by positivity)
lemma target_bounds (u : ℝ) : 0 < target R u ∧ target R u ≤ 1 := by
  have h := denominator R u
  have hp : 0 < 1+2*R.a*bulge (trans R.a c u) := by linarith
  exact ⟨div_pos one_pos hp,(div_le_one hp).mpr h⟩
lemma target_one (u : ℝ) : target R u = 1 ↔ |u| = c := by
  have hh : 1+2*R.a*bulge (trans R.a c u) ≠ 0 := by linarith [denominator R u]
  rw [target,div_eq_one_iff_eq hh,eq_comm,add_eq_left,mul_eq_zero_iff_left
    (mul_ne_zero (by norm_num) R.ha.ne'),bulge_zero,abs_eq c_pos.le]
  have h := (trans_mono R.ha c_pos c_lt).injective
  change (trans R.a c u = 0 ∨ trans R.a c u = 1) ↔ _
  rw [← trans_lo (a := R.a) c_pos,← trans_hi (a := R.a) c_pos,h.eq_iff,h.eq_iff,or_comm]
def f : C(↥PlaneDisk,ℝ) := ⟨fun z => (Graph.width (v z)),by
  unfold Graph.width v clamp
  fun_prop⟩
def g : C(↥PlaneDisk,ℝ) := ⟨fun z => (target R (v z)),by
  have hc := bulge_smooth.continuous
  have ht := trans_cont R.a c
  have hd : ∀ z : PlaneDisk, 1+2*R.a*bulge (trans R.a c (v z)) ≠ 0 :=
    fun z => by linarith [denominator R (v z)]
  unfold target v clamp
  fun_prop (disch := exact hd)⟩
lemma f_bounds (z : PlaneDisk) : 0 < f z ∧ f z ≤ 1 :=
  width_bounds (v_le z)
lemma g_bounds (z : PlaneDisk) : 0 < g R z ∧ g R z ≤ 1 :=
  target_bounds R _
lemma coincide (z : PlaneDisk) : f z = 1 ↔ g R z = 1 :=
  (width_one (v_le z)).trans (target_one R _).symm
open Adjust SphereBand Set
def reparam : Ball ≃ₜ Ball :=
  let m := mapBall f (g R) f_bounds (g_bounds R) (coincide R)
  (Equiv.ofBijective m (bijective f (g R) f_bounds (g_bounds R) (coincide R))).toHomeomorphOfContinuousClosed
    m.continuous m.continuous.isClosedMap
lemma match_mark (p : Ball) (b : Bool) (hv : |p.2.val.re| ≤ c) :
    (reparam R p).1.val = (sign b).val * target R p.2.val.re ↔
      p.1.val = (sign b).val * Graph.width p.2.val.re := by
  have e : shift (f p.2) (g R p.2) p.1.val =
      shift (f p.2) (g R p.2) ((sign b).val * f p.2) ↔ p.1.val = (sign b).val * f p.2 :=
    (strict (f_bounds p.2) (g_bounds R p.2) (coincide R p.2)).injective.eq_iff
  rw [at_mark (f_bounds p.2).1] at e
  have h : v p.2 = p.2.val.re := by
    rw [v,clamp,min_eq_left (abs_le.mp hv).2,max_eq_right (abs_le.mp hv).1]
  rw [← h]
  exact e
lemma wall_change (p : Ball) : reparam R p ∈ wall ↔ p ∈ wall := by
  let j := shift (f p.2) (g R p.2)
  have hi : Injective j := (strict (f_bounds _) (g_bounds R _) (coincide R _)).injective
  change (|j p.1.val| = 1 ∨ ‖p.2.val‖ = 1) ↔ (|p.1.val| = 1 ∨ ‖p.2.val‖ = 1)
  rw [abs_eq zero_le_one,abs_eq zero_le_one]
  have h : j 1 = 1 := one (f_bounds _) (coincide R _)
  have h' : j (-1) = -1 := neg_one (f_bounds _) (coincide R _)
  have fixed (x : ℝ) (hx : j x = x) : j p.1.val = x ↔ p.1.val = x :=
    ⟨fun e => hi (e.trans hx.symm),fun e => (congrArg j e).trans hx⟩
  exact or_congr (or_congr (fixed 1 h) (fixed (-1) h')) Iff.rfl
def front : Ball ≃ₜ ↥R.ball := (reparam R).trans (chart R)
lemma wall_iff (p : Ball) : (front R p).val ∈ R.exterior ↔ p ∈ wall :=
  (chart_wall R _).trans (wall_change R p)
lemma old (p : Ball) : (front R p).val ∈ includeSet R.K ↔ p ∈ branch := by
  refine (chart_branch R (reparam R p)).trans ?_
  rw [straight,straight]
  rfl
lemma moved (p : Ball) : (front R p).val ∈ includeSet R.J ↔ p ∈ other := by
  refine (Free.free R (reparam R p)).trans ?_
  rw [crossing_union,mem_union,Graph.graph,Graph.graph]
  constructor
  · rintro ⟨hv,hi,b,h⟩
    have he := (match_mark R p b hv).mp h
    cases b
    · exact Or.inl ⟨hv,hi,he⟩
    · exact Or.inr ⟨hv,hi,he⟩
  · rintro (⟨hv,hi,he⟩|⟨hv,hi,he⟩)
    · exact ⟨hv,hi,false,(match_mark R p false hv).mpr he⟩
    · exact ⟨hv,hi,true,(match_mark R p true hv).mpr he⟩
end Widths
end
end Pillow
namespace Chiral.SmoothData
section
open SphereBand LensTower MatchBoundary Set
section
abbrev RegularBall := ↥(Pillow.branchᶜ : Set Pillow.Ball)
local instance : LocallyPathConnectedSpace RegularBall := Pillow.regularLocal
lemma twist {Y : Type} [TopologicalSpace Y] (A : Slit.Atlas RegularBall)
    (f : C(Y,Pillow.Ball)) (N : Bool → Set Pillow.Ball)
    (he : ∀ i, A.test i = Subtype.val ⁻¹' N i)
    (hn : ∀ i, ∀ s : C(↥(N i ∩ Pillow.branchᶜ),Y), (∀ z, f (s z) = z.val) → False) :
    Slit.Twists A (cut f Pillow.branchᶜ) := by
  intro i g hg
  let r : C(↥(N i ∩ Pillow.branchᶜ),↥(A.test i)) :=
    ⟨fun z ↦ ⟨⟨z.val,z.property.2⟩,by rw [he]; exact z.property.1⟩,
      by apply subtype_mk; exact continuous_subtypeVal.subtype_mk _⟩
  let s : C(↥(N i ∩ Pillow.branchᶜ),Y) :=
    ⟨fun z ↦ (g (r z)).val,continuous_subtypeVal.comp (g.continuous.comp r.continuous)⟩
  exact hn i s (fun z ↦ congrArg Subtype.val (hg (r z)))
lemma footInterior (i : Bool) : (Pillow.middle,Pillow.foot i) ∉ Pillow.wall := by
  intro h
  rcases h with h|h
  · exact zero_ne_one ((abs_zero : |(0 : ℝ)| = 0).symm.trans h)
  · have hh := Pillow.cart_norm (Pillow.foot i)
    rw [Pillow.cart_foot,Prod.norm_def,norm_eq_abs,abs_mul,Pillow.sign_abs,mul_one,
      norm_zero,abs_of_pos Pillow.c_pos,max_eq_left Pillow.c_pos.le] at hh
    exact Pillow.c_lt.ne (hh.trans h)
variable {R : SmoothData} {K : Set Space}
lemma MarkedBox.slice (B : MarkedBox R K) (p : C(L9,Space)) (hp : IsDouble K p)
    (A : Slit.Atlas RegularBall)
    (N : Bool → Set Pillow.Ball) (ho : ∀ i, IsOpen (N i))
    (hm : ∀ i, (Pillow.middle,Pillow.foot i) ∈ N i)
    (he : ∀ i, A.test i = Subtype.val ⁻¹' N i) : Pillow.Slice (B.q p) := by
  have hf := twist A Pillow.proj N he (fun i ↦ Pillow.noSection i (N i) (ho i) (hm i))
  have ht := twist A (B.q p) N he (fun i ↦ B.noSection p hp (ho i) (hm i)
    (by rw [Pillow.straight]; cases i <;> simp) (footInterior i))
  have two (y : RegularBall) : card (cut (B.q p) Pillow.branchᶜ ⁻¹' {y}) = 2 :=
    (card_congr (fibres _ _ _)).trans ((card_congr (B.fibreMap p y.val)).trans
      (hp.2.2.2.2.1 _ ((not_congr (B.branches _)).mpr y.property)))
  obtain ⟨E,hE⟩ := Slit.matching Pillow.double.sheets (B.cover p hp) Pillow.double.two two hf ht
  have hm' (z : Pillow.OpenAnnulus) :
      Pillow.proj (Pillow.axes.symm (Pillow.middle,z.val)) ∈ Pillow.branchᶜ := by
    rw [Pillow.proj_axes]
    exact z.property
  let r : C(Pillow.OpenAnnulus,Pillow.OpenSolid) :=
    ⟨fun z ↦ ⟨_,hm' z⟩,
      (Pillow.axes.symm.continuous.comp
        (continuous_const.prodMk continuous_subtypeVal)).subtype_mk _⟩
  refine ⟨⟨fun z ↦ (E (r z)).val,continuous_subtypeVal.comp (E.continuous.comp r.continuous)⟩,?_,?_⟩
  · intro a b h
    have e := E.injective (Subtype.ext h)
    have t := Pillow.axes.symm.injective (congrArg Subtype.val e)
    exact Subtype.ext (congrArg Prod.snd t)
  · intro z
    exact (congrArg Subtype.val (hE (r z))).trans (Pillow.proj_axes _ _ _)
end
def tangles (R : SmoothData) : Slices R := by
  have := Pillow.regularLocal
  let A : R.MarkedBox (includeSet R.K) :=
    ⟨Pillow.Widths.front R,Pillow.Widths.wall_iff R,Pillow.Widths.old R⟩
  let B : R.MarkedBox (includeSet R.J) :=
    ⟨Pillow.turn.trans A.e,fun p => (A.wall _).trans (Pillow.turn_wall_iff p),
      fun p => (Pillow.Widths.moved R (Pillow.turn p)).trans Pillow.turn.injective.mem_set_image⟩
  refine ⟨A,B,?_,
    A.slice R.left R.before Pillow.regularAtlas Pillow.half Pillow.half_open
      Pillow.half_mem Pillow.half_eq,
    B.slice R.right R.after Pillow.regularAtlas Pillow.half Pillow.half_open
      Pillow.half_mem Pillow.half_eq⟩
  intro z
  change A.e (Pillow.turn (Pillow.boundary z.swap)) = _
  rw [Pillow.turn_boundary,Prod.swap_swap]
end
section
open SphereBand Pillow Set NormedSpace
open scoped Classical
variable (R : SmoothData)
def midArc (b : Bool) : SphereBand.Space := (chart R (line b middle)).val
lemma mid_in (b : Bool) : R.midArc b ∈ includeSet R.K := by
  rw [midArc,chart_branch,straight]
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl
lemma mid_out (b : Bool) : R.midArc b ∉ R.exterior := by
  rw [midArc,chart_wall,wall_line]
  simp [middle]
lemma mid_ne : R.midArc false ≠ R.midArc true := fun h =>
  distinct (congrArg Prod.snd ((chart R).injective (Subtype.ext h)))
def avoid : Set Ball := {p | p.1 = middle ∨ ‖p.2.val‖ = 1}
lemma avoid_closed : IsClosed avoid :=
  (isClosed_eq continuous_fst continuous_const).union
    (isClosed_eq (by fun_prop : Continuous fun p : Ball => ‖p.2.val‖) continuous_const)
def caps : Set SphereBand.Space :=
  ((fun p => (chart R p).val) '' avoid)ᶜ
lemma caps_open : IsOpen R.caps :=
  (avoid_closed.isCompact.image (continuous_subtypeVal.comp (chart R).continuous)).isClosed.isOpen_compl
lemma caps_knot (x : SphereBand.Space) (hx : x ∈ includeSet R.K)
    (hp : x ≠ R.midArc false) (hq : x ≠ R.midArc true) : x ∈ R.caps := by
  rintro ⟨z,hz,rfl⟩
  rw [chart_branch,line_union] at hx
  have e (b : Bool) (u : Pillow.J) (h : line b u ∈ avoid) : u = middle := by
    rcases h with e|e
    · exact e
    · have he := (wall_line b middle).mp (Or.inr e)
      simp [middle] at he
  rcases hx with ⟨u,rfl⟩|⟨u,rfl⟩
  · exact hp (by rw [e false u hz]; rfl)
  · exact hq (by rw [e true u hz]; rfl)
def halves : Set ↥R.caps := Subtype.val ⁻¹' R.ball
def insideCoords (x : R.halves) := (chart R).symm ⟨x.val.val,x.prop⟩
lemma restore (x : R.halves) : (chart R (R.insideCoords x)).val = x.val.val :=
  congrArg Subtype.val ((chart R).apply_symm_apply _)
lemma avoids (x : R.halves) : R.insideCoords x ∉ avoid :=
  fun e => x.val.prop ⟨_,e,R.restore x⟩
lemma noncentral (x : R.halves) : (R.insideCoords x).1.val ≠ 0 :=
  fun e => R.avoids x (Or.inl (Subtype.ext e))
def endCoord (x : R.halves) : Pillow.J := ⟨NormedSpace.normalize (R.insideCoords x).1.val,by
  have hn := norm_normalize (R.noncentral x)
  rw [norm_eq_abs] at hn
  exact abs_le.mp hn.le⟩
lemma end_cont : Continuous R.endCoord := by
  have hu : Continuous (fun x => (R.insideCoords x).1.val) := by unfold insideCoords; fun_prop
  apply subtype_mk
  unfold NormedSpace.normalize
  exact (hu.norm.inv₀ fun x => norm_ne_zero_iff.mpr (R.noncentral x)).smul hu
def capImage (x : R.halves) : SphereBand.Space :=
  (chart R (R.endCoord x,(R.insideCoords x).2)).val
lemma cap_in (x : R.halves) : R.capImage x ∈ R.exterior := by
  rw [capImage,chart_wall]
  exact Or.inl ((norm_eq_abs _).symm.trans (norm_normalize (R.noncentral x)))
lemma cap_fixed (x : R.halves) (h : x.val.val ∈ R.exterior) : R.capImage x = x.val.val := by
  rw [← R.restore x,chart_wall] at h
  have he : R.endCoord x = (R.insideCoords x).1 :=
    Subtype.ext (normalize_eq_self_of_norm_eq_one
      ((norm_eq_abs _).trans (h.resolve_right fun hn => R.avoids x (Or.inr hn))))
  rw [capImage,he,Prod.mk.eta,R.restore]
lemma cap_knot (x : R.halves) : R.capImage x ∈ includeSet R.K ↔ x.val.val ∈ includeSet R.K := by
  rw [← R.restore x,capImage,chart_branch,chart_branch,straight,straight]
def pushCap (x : R.caps) : SphereBand.Space :=
  if h : x ∈ R.halves then R.capImage ⟨x,h⟩ else x.val
lemma push_fixed (x : R.caps) (h : x.val ∈ R.exterior) : R.pushCap x = x.val := by
  unfold pushCap
  split
  · exact R.cap_fixed _ h
  · rfl
lemma push_exterior (x : R.caps) : R.pushCap x ∈ R.exterior := by
  unfold pushCap
  split
  · exact R.cap_in _
  · exact (show x.val ∈ R.ball ∪ R.exterior by rw [R.covers]; trivial).resolve_left (by assumption)
lemma push_rim (x : R.caps) (h : x.val ∉ R.exterior) : R.pushCap x ∈ R.ball := by
  have hx : x ∈ R.halves :=
    (show x.val ∈ R.ball ∪ R.exterior by rw [R.covers]; trivial).resolve_right h
  rw [pushCap,dite_eq_left hx]
  exact (chart R _).prop
lemma push_knot (x : R.caps) : R.pushCap x ∈ includeSet R.K ↔ x.val ∈ includeSet R.K := by
  unfold pushCap
  split
  · exact R.cap_knot _
  · rfl
lemma push_cont : Continuous R.pushCap := by
  have h₁ : ContinuousOn R.pushCap R.halves := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : R.halves.domRestrict R.pushCap = R.capImage :=
      funext fun x => dite_eq_left x.prop
    rw [he]
    have hi : Continuous R.insideCoords := by unfold insideCoords; fun_prop
    exact continuous_subtypeVal.comp ((chart R).continuous.comp (R.end_cont.prodMk hi.snd))
  have h₂ : ContinuousOn R.pushCap (Subtype.val ⁻¹' R.exterior) :=
    continuous_subtypeVal.continuousOn.congr fun x hx => R.push_fixed x hx
  have hc := h₁.union_of_isClosed h₂ (R.closedBall.preimage continuous_subtypeVal)
    (R.closedExterior.preimage continuous_subtypeVal)
  unfold halves at hc
  rw [← preimage_union,R.covers,preimage_univ,continuousOn_univ] at hc
  exact hc
end
end Chiral.SmoothData
namespace DetectBoundary
open Set MatchBoundary PiHandle
variable {W Z : Type} [TopologicalSpace W] [TopologicalSpace Z]
def Moves (U K : Set W) : Prop :=
  ∃ V : Set W, IsOpen V ∧ (∀ w, w ∈ U ∨ w ∈ V) ∧
    ∃ H : C(I × ↥V,W), (∀ x, H (0,x) ∈ K) ∧ (∀ x, H (1,x) = x.val) ∧
      ∀ t x, x.val ∈ U → H (t,x) ∈ U
lemma Moves.homotopy {U K : Set W} (ht : Moves U K) (m : C(Z,W)) (hs : K ⊆ range m) :
    ∃ V : Set W, IsOpen V ∧ (∀ w, w ∈ U ∨ w ∈ V) ∧
    ∃ r : C(↥(punctured U V), ↥(range (cut m U))),
    ((incl (range (cut m U))).comp r).Homotopic (incl (punctured U V)) := by
  obtain ⟨V,hv,hcov,H,h0,h1,hr⟩ := ht
  let A := ↥(punctured U V)
  let j : C(A,↥V) := ⟨fun x => ⟨x.val.val,x.prop⟩,
    (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _⟩
  let f : C(I × A,↥U) := ⟨fun z => ⟨H (z.1,j z.2),hr _ _ z.2.val.prop⟩,
    (H.continuous.comp (continuous_fst.prodMk (j.continuous.comp continuous_snd))).subtype_mk _⟩
  have hf (x : A) : f (0,x) ∈ range (cut m U) := by
    obtain ⟨z,hz⟩ := hs (h0 (j x))
    exact ⟨⟨z,show m z ∈ U by rw [hz]; exact (f (0,x)).prop⟩,Subtype.ext hz⟩
  let r : C(A,↥(range (cut m U))) := ⟨fun x => ⟨f (0,x),hf x⟩,
    (f.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  exact ⟨V,hv,hcov,r,⟨⟨f,fun _ => rfl,fun x => Subtype.ext (h1 (j x))⟩⟩⟩
lemma stop {D B : Set W} (hD : IsClosed D) (hB : IsOpen B)
    (T : Set Z) (ht : IsCompact T) (H : C(I × Z,W))
    (safe : ∀ t : I, t < 1 → ∀ z ∈ T, H (t,z) ∈ B)
    (land : ∀ z ∈ T, H (1,z) ∉ D) :
    ∃ (d : I) (O : Set Z), IsOpen O ∧ T ⊆ O ∧ (∀ z ∈ O, H (d,z) ∉ D) ∧
      ∀ t : I, ∀ z ∈ O, H (σ t * d,z) ∈ B := by
  have sub : ({1} : Set I) ×ˢ T ⊆ H ⁻¹' Dᶜ := by
    rintro ⟨u,z⟩ ⟨hu,hz⟩
    exact (show u = 1 from hu).symm ▸ (show H (1,z) ∈ Dᶜ from land z hz)
  obtain ⟨J,U,hJ,hU,h1,hT,hJU⟩ :=
    generalized_tube_lemma isCompact_singleton ht (hD.isOpen_compl.preimage H.continuous) sub
  have ex : ∃ d ∈ J, d < (1 : I) := by
    by_contra! hn
    have eq : J = {1} := Subset.antisymm
      (fun d hd => le_antisymm (unitInterval.le_one d) (hn d hd)) h1
    have hc : IsClopen J := ⟨eq.symm ▸ isClosed_singleton,hJ⟩
    have h0 : (0 : I) ∈ J := (hc.eq_univ ⟨_,h1 rfl⟩).symm ▸ mem_univ _
    exact zero_ne_one (le_antisymm zero_le_one (hn 0 h0))
  obtain ⟨d,hd,hd1⟩ := ex
  let G : C(I × Z,W) := ⟨fun p => H (σ p.1 * d,p.2),by fun_prop⟩
  have sub' : (univ : Set I) ×ˢ T ⊆ G ⁻¹' B := by
    rintro ⟨u,z⟩ ⟨-,hz⟩
    have h : σ u * d ≤ d :=
      show ((σ u).val * d.val) ≤ d.val from mul_le_of_le_one_left d.prop.1 (σ u).prop.2
    exact safe _ (lt_of_le_of_lt h hd1) z hz
  obtain ⟨_,V,-,hV,hu,ht',hUV⟩ :=
    generalized_tube_lemma isCompact_univ ht (hB.preimage G.continuous) sub'
  exact ⟨d,U ∩ V,hU.inter hV,subset_inter hT ht',fun _ h => hJU ⟨hd,h.1⟩,
    fun t z h => hUV (show (t,z) ∈ _ ×ˢ V from ⟨hu (mem_univ t),h.2⟩)⟩
end DetectBoundary
namespace Chiral.SmoothData
open Set SphereBand DetectBoundary BandCharts
lemma move_from_flow (R : SmoothData) (A : Set Space) (ha : IsOpen A)
    (ha' : ∀ x ∈ includeSet R.K, x ≠ R.midArc true → x ∈ A)
    (H : C(I × ↥A,Space)) (h0 : ∀ x, H (0,x) = x.val)
    (reg : ∀ t x, H (t,x) ∈ includeSet R.K ↔ x.val ∈ includeSet R.K)
    (h : ∀ x : ↥A, x.val ∈ includeSet R.K → x.val ≠ R.midArc false → x.val ≠ R.midArc true →
      (∀ t : I, t < 1 → H (t,x) ≠ R.midArc false ∧ H (t,x) ≠ R.midArc true) ∧
      H (1,x) = R.midArc false) :
    Moves R.regular ((Subtype.val : R.exterior → Space) ⁻¹' R.ball) := by
  let D := R.exterior ∩ includeSet R.K
  have neq {x} (hx : x ∈ R.exterior) (b : Bool) : x ≠ R.midArc b :=
    fun e => R.mid_out b (e ▸ hx)
  have sub : D ⊆ A := fun x hx => ha' x hx.2 (neq hx.1 _)
  let T := (Subtype.val : A → Space) ⁻¹' D
  have hk : IsCompact D :=
    ((knot_cpt R.smooth).image OnePoint.continuous_coe).inter_left R.closedExterior
  have ht : IsCompact T := (IsEmbedding.subtypeVal.isCompact_preimage_iff
    (show D ⊆ range (Subtype.val : A → Space) from fun _ hx => ⟨⟨_,sub hx⟩,rfl⟩)).mpr hk
  have safe (t : I) (hlt : t < 1) (z : ↥A) (hz : z ∈ T) : H (t,z) ∈ R.caps := by
    obtain ⟨hp,hq⟩ := (h z hz.2 (neq hz.1 _) (neq hz.1 _)).1 t hlt
    exact R.caps_knot _ ((reg t z).mpr hz.2) hp hq
  have land (z : ↥A) (hz : z ∈ T) : H (1,z) ∉ R.exterior := by
    rw [(h z hz.2 (neq hz.1 _) (neq hz.1 _)).2]
    exact R.mid_out _
  obtain ⟨d,O,ho,hT,hl,hs⟩ := stop R.closedExterior R.caps_open T ht H safe land
  let V : Set ↥R.exterior := Subtype.val ⁻¹' ((Subtype.val : A → Space) '' O)
  have hv : IsOpen V := (ha.isOpenMap_subtypeVal O ho).preimage continuous_subtypeVal
  have cover (w : R.exterior) : w ∈ R.regular ∨ w ∈ V := by
    by_cases hw : w.val ∈ includeSet R.K
    · exact Or.inr ⟨⟨w.val,sub ⟨w.prop,hw⟩⟩,hT ⟨w.prop,hw⟩,rfl⟩
    · exact Or.inl hw
  let a : C(↥V,↥A) := ⟨fun x => ⟨x.val.val,(image_subset_range _ _ x.prop).elim
    fun y hy => hy ▸ y.prop⟩,by fun_prop⟩
  have ao (x) : a x ∈ O := Subtype.val_injective.mem_set_image.mp x.prop
  let f : C(I × ↥V, ↥R.caps) := ⟨fun p =>
    ⟨H (σ p.1 * d,a p.2),hs _ _ (ao _)⟩,by fun_prop⟩
  let g : C(I × ↥V, ↥R.exterior) :=
    ⟨fun p => ⟨R.pushCap (f p),R.push_exterior _⟩,(R.push_cont.comp f.continuous).subtype_mk _⟩
  refine ⟨V,hv,cover,g,?_,?_,?_⟩
  · intro x
    apply R.push_rim (f (0,x))
    change H (σ (0 : I) * d,a x) ∉ R.exterior
    rw [unitInterval.symm_zero,one_mul]
    exact hl _ (ao _)
  · intro x
    have he : (f (1,x)).val = x.val.val := by
      change H (σ (1 : I) * d,a x) = (a x).val
      rw [unitInterval.symm_one,zero_mul,h0]
    exact Subtype.ext ((R.push_fixed (f (1,x)) (he.symm ▸ x.val.prop)).trans he)
  · intro t x hx
    exact fun hn => hx ((reg _ _).mp ((R.push_knot (f (t,x))).mp hn))
end Chiral.SmoothData
namespace Chiral.Orbit
section
open SphereBand LensTower LensBranch Set
def turn (t : ℝ) (x : S3) : S3 :=
  ⟨!₂[phase t ^ 9 * x.val 0, phase t ^ 2 * x.val 1], by
    apply circle_mem
    simp only [norm_mul,norm_pow,norm_phase,one_pow,one_mul]
    rw [← TorusChart.normV,mem_sphere_zero_iff_norm.mp x.property,one_pow]⟩
lemma turn_cont : Continuous (fun v : ℝ × S3 => turn v.1 v.2) := by
  apply subtype_mk
  change Continuous (fun v : ℝ × S3 =>
    (!₂[phase v.1 ^ 9 * v.2.val 0, phase v.1 ^ 2 * v.2.val 1] : V))
  unfold phase
  fun_prop
lemma phase_add (t u : ℝ) : phase (t+u) = phase t * phase u := by
  rw [phase,ofReal_add,add_mul,Complex.exp_add]
  rfl
lemma phase_ne (t : ℝ) : phase t ≠ 0 := Complex.exp_ne_zero _
lemma turn_zero (x : S3) : turn 0 x = x := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [turn,phase]
lemma turn_cancel (t : ℝ) (x : S3) : turn (-t) (turn t x) = x := by
  have h : phase (-t) = (phase t)⁻¹ := by simp [phase,Complex.exp_neg]
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [turn,h,phase_ne t]
def amp : ℂ := ↑(sqrt (1/2 : ℝ))
lemma amp_ne : amp ≠ 0 := by unfold amp; exact ofReal_ne_zero.mpr (by positivity)
lemma coord0 (t : ℝ) : (standard t).val 0 = amp * phase t^9 := by
  rw [standard_zero,phase_pow]
  norm_num [amp]
lemma coord1 (t : ℝ) : (standard t).val 1 = amp * phase t^2 := by
  rw [standard_one,phase_pow]
  norm_num [amp]
lemma turn_standard (t u : ℝ) : turn t (standard u) = standard (t+u) := by
  apply Subtype.ext
  ext i
  fin_cases i
  · change phase t ^ 9 * (standard u).val 0 = (standard (t+u)).val 0
    rw [coord0,coord0,phase_add]
    ring
  · change phase t ^ 2 * (standard u).val 1 = (standard (t+u)).val 1
    rw [coord1,coord1,phase_add]
    ring
lemma turn_range (t : ℝ) (x : S3) :
    turn t x ∈ range standard ↔ x ∈ range standard := by
  constructor
  · rintro ⟨u,h⟩
    exact ⟨-t+u,by rw [← turn_standard,h,turn_cancel]⟩
  · rintro ⟨u,rfl⟩
    exact ⟨t+u,(turn_standard t u).symm⟩
def key (x : S3) : ℂ := (x.val 0) * (conj (x.val 1))^4 / amp^5
lemma key_cont : Continuous key := by unfold key; fun_prop
lemma key_standard (t : ℝ) : key (standard t) = phase t := by
  have hc : conj (phase t) = (phase t)⁻¹ := by
    simp [phase,← Complex.exp_conj,Complex.exp_neg]
  have ha : conj amp = amp := by simp [amp]
  have h := amp_ne
  have hn := phase_ne t
  rw [key,coord0,coord1,map_mul,map_pow,hc,ha]
  field_simp
lemma separates : InjOn key (range standard) := by
  rintro _ ⟨t,rfl⟩ _ ⟨u,rfl⟩ he
  rw [key_standard,key_standard] at he
  apply Subtype.ext
  ext i
  fin_cases i
  · exact (coord0 t).trans (by rw [he]; exact (coord0 u).symm)
  · exact (coord1 t).trans (by rw [he]; exact (coord1 u).symm)
lemma key_norm (x : S3) (hx : x ∈ range standard) : ‖key x‖ = 1 := by
  obtain ⟨t,rfl⟩ := hx
  rw [key_standard,norm_phase]
lemma key_turn (t : ℝ) (x : S3) (hx : x ∈ range standard) :
    key (turn t x) = phase t * key x := by
  obtain ⟨u,rfl⟩ := hx
  rw [turn_standard,key_standard,key_standard,phase_add]
end
section
open LensTower LensBranch Set Real
def shifted (q x : S3) := -(key x / key q)
def angle (q x : S3) := Complex.arg (shifted q x)
def domain (q : S3) := shifted q ⁻¹' Complex.slitPlane
lemma shifted_cont (q : S3) : Continuous (shifted q) := key_cont.div_const _ |>.neg
lemma domain_open (q : S3) : IsOpen (domain q) :=
  Complex.isOpen_slitPlane.preimage (shifted_cont q)
lemma angle_cont (q : S3) : ContinuousOn (angle q) (domain q) := by
  intro x hx
  exact ((Complex.continuousAt_arg hx).comp (shifted_cont q).continuousAt).continuousWithinAt
lemma shifted_self {q : S3} (hq : q ∈ range standard) : shifted q q = -1 := by
  have hn : key q ≠ 0 := norm_ne_zero_iff.mp ((key_norm q hq).trans_ne one_ne_zero)
  rw [shifted,div_self hn]
lemma shifted_norm {q x : S3} (hq : q ∈ range standard) (hx : x ∈ range standard) :
    ‖shifted q x‖ = 1 := by
  rw [shifted,norm_neg,norm_div,key_norm q hq,key_norm x hx,div_one]
lemma angle_inj {q : S3} (hq : q ∈ range standard) :
    InjOn (angle q) (range standard) := by
  intro x hx y hy h
  have hh := Complex.ext_norm_arg ((shifted_norm hq hx).trans (shifted_norm hq hy).symm) h
  have hn : key q ≠ 0 := norm_ne_zero_iff.mp ((key_norm q hq).trans_ne one_ne_zero)
  exact separates hx hy ((div_left_inj₀ hn).mp (neg_injective hh))
lemma at_cut {q : S3} (hq : q ∈ range standard) : angle q q = π := by
  rw [angle,shifted_self hq,Complex.arg_neg_one]
lemma in_domain {q x : S3} (hq : q ∈ range standard) (hx : x ∈ range standard)
    (h : x ≠ q) : x ∈ domain q := by
  apply Complex.mem_slitPlane_iff_arg.mpr
  refine ⟨?_, norm_ne_zero_iff.mp ((shifted_norm hq hx).trans_ne one_ne_zero)⟩
  intro hh
  exact h (angle_inj hq hx hq (hh.trans (at_cut hq).symm))
lemma angle_lt {q x : S3} (hx : x ∈ domain q) : angle q x < π :=
  lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi hx)
def delta (p q : S3) (t : I) (x : S3) := t.val * (angle q p - angle q x)
def move (p q : S3) (t : I) (x : S3) := turn (delta p q t x) x
lemma angle_move {p q x : S3} (hp : p ∈ domain q) (hq : q ∈ range standard)
    (hx : x ∈ range standard) (hd : x ∈ domain q) (t : I) :
    angle q (move p q t x) = delta p q t x + angle q x := by
  have hk : phase (angle q x) = shifted q x := by
    simpa [phase,angle,shifted_norm hq hx] using Complex.norm_mul_exp_arg_mul_I (shifted q x)
  have hh : shifted q (move p q t x) = phase (delta p q t x + angle q x) := by
    rw [phase_add,hk,move,shifted,shifted,key_turn _ x hx]
    ring
  change Complex.arg (shifted q (move p q t x)) = _
  rw [hh]
  have hp' : -π < angle q p := Complex.neg_pi_lt_arg _
  have hx' : -π < angle q x := Complex.neg_pi_lt_arg _
  have u : 0 ≤ 1-t.val := sub_nonneg.mpr t.property.2
  have l : 0 ≤ t.val := t.property.1
  have h₁ : -π < delta p q t x + angle q x := by
    unfold delta
    rcases l.eq_or_lt with h|h
    · rw [← h,zero_mul,zero_add]
      exact hx'
    nlinarith [mul_lt_mul_of_pos_left hp' h,mul_le_mul_of_nonneg_left hx'.le u]
  have h₂ : delta p q t x + angle q x ≤ π := by
    unfold delta
    nlinarith [mul_le_mul_of_nonneg_left (angle_lt hp).le l,
      mul_le_mul_of_nonneg_left (angle_lt hd).le u]
  simpa only [Circle.coe_exp,phase] using Circle.arg_exp h₁ h₂
lemma reach {p q x : S3} (hp : p ∈ range standard) (hq : q ∈ range standard)
    (hn : p ≠ q) (hx : x ∈ range standard) (hd : x ∈ domain q) :
    move p q 1 x = p := by
  apply angle_inj hq ((turn_range _ _).mpr hx) hp
  change angle q (move p q 1 x) = angle q p
  rw [angle_move (in_domain hq hp hn) hq hx hd]
  simp [delta]
lemma avoid {p q x : S3} (hp : p ∈ range standard) (hq : q ∈ range standard)
    (hn : p ≠ q) (hx : x ∈ range standard) (hd : x ∈ domain q) (hx' : x ≠ p)
    {t : I} (ht : t < 1) : move p q t x ≠ p ∧ move p q t x ≠ q := by
  have hd' := in_domain hq hp hn
  have hh := angle_move hd' hq hx hd t
  have h : t.val < 1 := ht
  unfold delta at hh
  constructor
  · intro hmp
    rw [hmp] at hh
    apply hx' (angle_inj hq hx hp ?_)
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (1-t.val) * (angle q x-angle q p) = 0 by
      linarith)).resolve_left (sub_pos.mpr h).ne'
  · intro hmq
    rw [hmq,at_cut hq] at hh
    nlinarith [mul_lt_mul_of_pos_left (angle_lt hd) (sub_pos.mpr h),
      mul_le_mul_of_nonneg_left (angle_lt hd').le t.property.1]
end
end Chiral.Orbit
namespace Chiral.SmoothData
section
open SphereBand LensTower LensBranch TorusChart Set Orbit
def regionOf (e : Space ≃ₜ S3) (q : Space) : Set Space := e ⁻¹' domain (e q)
def pointFlow (e : Space ≃ₜ S3) (p q : Space) (w : I × ↥(regionOf e q)) :=
  e.symm (move (e p) (e q) w.1 (e w.2.val))
lemma ang_cont (e : Space ≃ₜ S3) (q : Space) :
    Continuous (fun x : ↥(regionOf e q) => angle (e q) (e x.val)) :=
  (angle_cont (e q)).comp_continuous (e.continuous.comp continuous_subtypeVal)
    (fun x => x.property)
lemma delta_cont (e : Space ≃ₜ S3) (p q : Space) :
    Continuous (fun w : I × ↥(regionOf e q) => delta (e p) (e q) w.1 (e w.2.val)) := by
  unfold delta
  have ht : Continuous (fun w : I × ↥(regionOf e q) => w.1.val) := by fun_prop
  have ha : Continuous (fun w : I × ↥(regionOf e q) => angle (e q) (e w.2.val)) :=
    (ang_cont e q).comp continuous_snd
  exact ht.mul (continuous_const.sub ha)
def runFlow (e : Space ≃ₜ S3) (p q : Space) : C(I × ↥(regionOf e q),Space) := by
  refine ⟨pointFlow e p q,?_⟩
  have hu : Continuous (fun w : I × ↥(regionOf e q) => e w.2.val) := by fun_prop
  have hd := (delta_cont e p q).prodMk hu
  have ht := turn_cont.comp hd
  have hh := e.symm.continuous.comp ht
  exact hh
lemma action (e : Space ≃ₜ S3) (p q : Space) (t : I) (x : ↥(regionOf e q)) :
    e (runFlow e p q (t,x)) = move (e p) (e q) t (e x.val) := by
  change e (e.symm (move (e p) (e q) t (e x.val))) = _
  rw [e.apply_symm_apply]
open DetectBoundary (Moves)
lemma exterior_motion (R : SmoothData) :
    Moves R.regular ((Subtype.val : R.exterior → Space) ⁻¹' R.ball) := by
  obtain ⟨e,he,-⟩ := R.before.2.2.2.2.2
  have he (x : Space) : e x ∈ range standard ↔ x ∈ includeSet R.K := by
    rw [← he,e.injective.mem_set_image]
  let p := R.midArc false
  let q := R.midArc true
  have hp' := (he p).mpr (R.mid_in false)
  have hq' := (he q).mpr (R.mid_in true)
  have hn : e p ≠ e q := e.injective.ne R.mid_ne
  refine R.move_from_flow (regionOf e q) ((domain_open (e q)).preimage e.continuous)
    ?_ (runFlow e p q) ?_ ?_ ?_
  · intro x hx hx'
    exact in_domain hq' ((he x).mpr hx) (e.injective.ne hx')
  · intro x
    apply e.injective
    rw [action,move]
    simp [delta,turn_zero]
  · intro t x
    rw [← he,← he x.val,action,move,turn_range]
  · intro x hx hx' _
    have hxK := (he x.val).mpr hx
    have hA : e x.val ∈ domain (e q) := x.property
    constructor
    · intro t ht
      obtain ⟨hp'',hq''⟩ := Orbit.avoid hp' hq' hn hxK hA (e.injective.ne hx') ht
      rw [← action e p q t x] at hp'' hq''
      exact ⟨fun h => hp'' (congrArg e h),fun h => hq'' (congrArg e h)⟩
    · apply e.injective
      rw [action,reach hp' hq' hn hxK hA]
end
section
open SphereBand Set MatchBoundary DetectBoundary
lemma detect_auto (R : SmoothData)
    (paths : PathConnectedSpace ↥(cut R.left R.exterior ⁻¹' R.regular))
    (localPaths : LocallyPathConnectedSpace ↥(cut R.left R.exterior ⁻¹' R.regular))
    {j : C(S1 × S1, ↥(R.left ⁻¹' R.exterior))}
    (F : Dual.Filling Dual.standard j) (hF : ∀ x, F.i x = x.val)
    (m : C(S1 × S1, ↥R.exterior)) (h : (cut R.left R.exterior).comp j = m)
    (hz : PreconnectedSpace ↥(m ⁻¹' R.regular)) (o : ↥(m ⁻¹' R.regular)) :
    Detects (cut m R.regular) o := by
  let := R.exterior_contractible
  let := R.exterior_locally
  let := R.openRegular.locallyPathConnectedSpace
  have charts := charts_of_retract R.openRegular (puncture R.center) R.radial R.sec R.retract
  have hf := restrDouble R.left _ R.before _ _ R.regularLeft paths localPaths
  obtain ⟨V,hv,cover,r,H⟩ := R.exterior_motion.homotopy m (R.rim_marked F hF m h)
  exact of_filling _ _ F hF R.before.2.1 _ R.openRegular hf m h hz o charts V hv cover r H
end
end Chiral.SmoothData
namespace DetectBoundary
open Chiral SphereBand Set MatchBoundary CapHomology
open LensTower (L9)
open scoped LensTower
lemma paths_auto (R : SmoothData) (p : C(L9,Space)) (A : Set Space)
    (hp : IsDouble A p) (reg : ∀ b : R.exterior, b ∈ R.regular ↔ b.val ∉ A)
    {j : C(S1 × S1, ↥(p ⁻¹' R.exterior))}
    (F : Dual.Filling Dual.standard j) (hF : ∀ x, F.i x = x.val)
    (i : C(S1 × S1, ↥(p ⁻¹' R.exterior))) (hi : range i = range j)
    (m : C(S1 × S1, ↥R.exterior)) (h : (cut p R.exterior).comp i = m)
    (hz : PreconnectedSpace ↥(m ⁻¹' R.regular)) (o : ↥(m ⁻¹' R.regular)) :
    PathConnectedSpace ↥(cut p R.exterior ⁻¹' R.regular) ∧
    LocallyPathConnectedSpace ↥(cut p R.exterior ⁻¹' R.regular) :=
  paths_of_htpy R p A hp reg F hF i hi m h hz o (R.exterior_motion.homotopy m)
end DetectBoundary
namespace Chiral.SmoothData
open SphereBand LensTower MatchBoundary Set
open DetectBoundary
namespace Slices
variable {R : SmoothData} (S : Slices R)
lemma identified : ∃ E : ↥(R.left ⁻¹' R.exterior) ≃ₜ ↥(R.right ⁻¹' R.exterior),
    (∀ x, R.right (E x).val = R.left x.val) ∧ (∀ z, E (S.F.j z) = S.k z) := by
  have := S.paths
  have hz : PreconnectedSpace ↥(S.m ⁻¹' R.regular) := inferInstance
  let o := arbitrary ↥(S.m ⁻¹' R.regular)
  have hX := paths_auto R R.left _ R.before R.regularLeft
    S.F.filling (fun _ ↦ rfl) S.F.j rfl S.m rfl hz o
  have hY := paths_auto R R.right _ R.after R.regularRight
    S.G.filling (fun _ ↦ rfl) S.k (swap_range S.k) S.m S.common hz o
  have hd := R.detect_auto hX.1 hX.2 S.F.filling (fun _ ↦ rfl) S.m rfl hz o
  have : CompactSpace ↥(R.left ⁻¹' R.exterior) := isCompact_iff_compactSpace.mp
    (R.closedExterior.preimage R.left.continuous).isCompact
  have : CompactSpace ↥(R.right ⁻¹' R.exterior) := isCompact_iff_compactSpace.mp
    (R.closedExterior.preimage R.right.continuous).isCompact
  have hf := restrDouble R.left _ R.before _ _ R.regularLeft hX.1 hX.2
  have hg := restrDouble R.right _ R.after _ _ R.regularRight hY.1 hY.2
  have hk : Injective S.k := by
    intro a b e
    have eq : Dual.swap S.k a.swap = Dual.swap S.k b.swap := e
    have he := Dual.torus_inj S.G.filling eq
    exact Prod.swap_injective he
  obtain ⟨E,he,hj⟩ := branched _ _ _ R.openRegular hf hg S.F.j S.k (Dual.torus_inj S.F.filling) hk
    _ (show (cut R.left R.exterior).comp S.F.j = S.m from rfl) S.common hz o hd
  exact ⟨E,fun x ↦ congrArg Subtype.val (he x),hj⟩
def dual : Dual.Pair := by
  have : CompactSpace ↥(R.left ⁻¹' R.exterior) :=
    isCompact_iff_compactSpace.mp (R.closedExterior.preimage R.left.continuous).isCompact
  exact ⟨_,S.F.j,S.F.filling,Dual.pullSecond (k := S.k) S.G.filling S.identified.choose
    S.identified.choose_spec.2⟩
lemma dual_agrees : Agrees R S.dual := by
  intro x
  exact (S.identified.choose_spec.1 x).symm
end Slices
def surgery (R : SmoothData) : Dual.Pair := R.tangles.dual
end Chiral.SmoothData
namespace Chiral
open CapHomology.RealHandle LensTower LensTower.Cyclic Exterior
def Vanishing (M : Dual.Pair) : Prop :=
  ∃ r : Path point point, Path.Homotopic.Quotient.mk r = Dual.angularTurn.toPath ∧
    ∀ a b : Weight M.X, a.cup b (Dual.torus M.j r) = 0
lemma from_product (M : Dual.Pair) (h : Vanishing M) : M.trace.HasCharacter := by
  obtain ⟨r,hr,hs⟩ := h
  let s := Dual.torus M.j r
  let u : Longitude (M.trace.A false) (horiz s 0) :=
    M.F.longitude _ rfl r hr _ (by
      intro t
      change M.j (r 0,r t) = _
      rw [r.source])
  let v : Longitude (M.trace.A true) (vert s 0) :=
    M.G.longitude _ rfl r hr _ (by
      intro t
      change M.j (r t,r 0) = M.j (r t,point)
      rw [r.source])
  obtain ⟨α,hα⟩ := connectedLensCharacter ((M.trace.A false).attachingCircle u.d u.t)
  obtain ⟨β,hβ⟩ := connectedLensCharacter ((M.trace.A true).attachingCircle v.d v.t)
  have hz : (weight α u.f).w (vert s 0) = 0 :=
    EdgeWeight.trivial α u.f _ (M.F.diskLoop _ rfl r)
  have hv : vert s 1 = vert s 0 := by
    ext1 t
    change M.j (r t,r 1) = M.j (r t,r 0)
    rw [r.source,r.target]
  have he : (weight α u.f).cup (weight β v.f) s = 0 := hs _ _
  rw [Weight.cup,hz,zero_mul,sub_zero,hv] at he
  exact (mul_eq_zero.mp he).elim (Exterior.extend u α hα) (Exterior.extend v β hβ)
end Chiral
namespace Exterior.Singular
open Simplicial
abbrev S (X : Type) [TopologicalSpace X] := TopCat.toSSet.obj (TopCat.of X)
abbrev Tri := Convexity.StdSimplex ℝ (Fin 3)

variable {X : Type} [TopologicalSpace X]

def edge (b : (S X) _⦋1⦌) : Edge X :=
  (TopCat.toSSetObjEquiv (TopCat.of X) _ b).comp
    ⟨Convexity.StdSimplex.homeomorphI.symm,Convexity.StdSimplex.homeomorphI.symm.continuous⟩

def realize (b : (S X) _⦋2⦌) : C(Tri,X) :=
  TopCat.toSSetObjEquiv (TopCat.of X) _ b

def face (i : Fin 3) (t : I) : Tri :=
  Convexity.StdSimplex.map i.succAbove (Convexity.StdSimplex.homeomorphI.symm t)

lemma edge_apply (b : (S X) _⦋2⦌) (i : Fin 3) (t : I) :
    edge ((S X).δ i b) t = realize b (face i t) := by rfl

lemma face_apply (i j : Fin 3) (t : I) :
    (face i t).weights j = (if i.succAbove 0 = j then 1 - t.val else 0) +
      (if i.succAbove 1 = j then t.val else 0) := by
  rw [face,Convexity.StdSimplex.weights_map,Finsupp.mapDomain_fintype,Fin.sum_univ_two,
    add_apply,Finsupp.single_apply,Finsupp.single_apply]
  have h₁ : (Convexity.StdSimplex.homeomorphI.symm t).weights 1 = t.val := by
    rw [← Convexity.StdSimplex.homeomorphI_apply_coe, Homeomorph.apply_symm_apply]
  have h₀ : (Convexity.StdSimplex.homeomorphI.symm t).weights 0 = 1 - t.val := by
    have h := Convexity.StdSimplex.total_fin_two (Convexity.StdSimplex.homeomorphI.symm t)
    rw [h₁] at h
    exact eq_sub_iff_add_eq.mpr h
  rw [h₀, h₁]
  simp [eq_comm]

def u (z : Tri) : I := ⟨1 - z.weights 0,sub_nonneg.mpr (Convexity.StdSimplex.weights_apply_le_one z _),
  sub_le_self _ (Convexity.StdSimplex.weights_nonneg (w := z) _)⟩
def v (z : Tri) : I := ⟨z.weights 2,Convexity.StdSimplex.weights_nonneg (w := z) _,Convexity.StdSimplex.weights_apply_le_one z _⟩

lemma cont_u : Continuous u :=
  (continuous_const.sub (Convexity.StdSimplex.continuous_weights_apply ℝ _)).subtype_mk _
lemma cont_v : Continuous v :=
  (Convexity.StdSimplex.continuous_weights_apply ℝ _).subtype_mk _

def lower (s : Sq X) : (S X) _⦋2⦌ :=
  (TopCat.toSSetObjEquiv (TopCat.of X) _).symm
    (s.comp ⟨fun z => (u z,v z),cont_u.prodMk cont_v⟩)
def upper (s : Sq X) : (S X) _⦋2⦌ :=
  (TopCat.toSSetObjEquiv (TopCat.of X) _).symm
    (s.comp ⟨fun z => (v z,u z),cont_v.prodMk cont_u⟩)
def diag (s : Sq X) : Edge X := ⟨fun t => s (t,t),by fun_prop⟩
lemma edges (s : Sq X) :
    edge ((S X).δ 0 (lower s)) = vert s 1 ∧ edge ((S X).δ 1 (lower s)) = diag s ∧
    edge ((S X).δ 2 (lower s)) = horiz s 0 ∧ edge ((S X).δ 0 (upper s)) = horiz s 1 ∧
    edge ((S X).δ 1 (upper s)) = diag s ∧ edge ((S X).δ 2 (upper s)) = vert s 0 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals
    ext t
    rw [edge_apply]
    apply congrArg s
    apply Prod.ext <;> apply Subtype.ext <;> simp [u,v,Homeomorph.ulift,face_apply,Fin.succAbove]
def collapse (p : I × I) : Tri := by
  refine (Convexity.StdSimplex.toOld (Fin 3)).symm ?_
  refine ⟨![(1-p.1.val)*(1-p.2.val),p.1.val*(1-p.2.val),p.2.val],?_,?_⟩
  · intro i
    fin_cases i
    · exact mul_nonneg (sub_nonneg.mpr p.1.property.2) (sub_nonneg.mpr p.2.property.2)
    · exact mul_nonneg p.1.property.1 (sub_nonneg.mpr p.2.property.2)
    · exact p.2.property.1
  · simp [Fin.sum_univ_succ]
    ring
lemma cont_collapse : Continuous collapse := by
  unfold collapse
  apply Continuous.comp (Convexity.StdSimplex.toOld (Fin 3)).symm.continuous
  fun_prop
lemma triangle (a : Weight X) (b : (S X) _⦋2⦌) :
    a.w (edge ((S X).δ 1 b)) =
      a.w (edge ((S X).δ 2 b)) + a.w (edge ((S X).δ 0 b)) := by
  let s : Sq X := (realize b).comp ⟨collapse,cont_collapse⟩
  have edges : horiz s 0 = edge ((S X).δ 2 b) ∧ vert s 1 = edge ((S X).δ 0 b) ∧
      vert s 0 = edge ((S X).δ 1 b) := by
    refine ⟨?_,?_,?_⟩
    all_goals
      ext t
      rw [edge_apply]
      apply congrArg (realize b)
      apply (Convexity.StdSimplex.toOld (Fin 3)).injective; apply Subtype.ext
      funext j
      change (collapse _).weights j = (face _ _).weights j
      rw [face_apply]
      fin_cases j <;> simp [collapse,Convexity.StdSimplex.toOld,Fin.succAbove]
  obtain ⟨bottom,right,left⟩ := edges
  have top : horiz s 1 = .const I (realize b (collapse (0,1))) := by
    ext t
    change realize b (collapse (t,1)) = realize b (collapse (0,1))
    apply congrArg (realize b)
    apply (Convexity.StdSimplex.toOld (Fin 3)).injective; apply Subtype.ext
    rw [collapse,collapse,Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply]; simp
  have h := a.closed s
  rw [bottom,right,left,top,a.zero,add_zero] at h
  exact h.symm
end Exterior.Singular
end
namespace SingularTest
open AlgebraicTopology Simplicial
variable (X : SSet.{0}) (a b : X _⦋1⦌ → ZMod 3)
def product (f : X _⦋2⦌) : ZMod 3 := a (X.δ 2 f) * b (X.δ 0 f)
lemma tetrahedron
    (ha : ∀ s : X _⦋2⦌, a (X.δ 1 s) = a (X.δ 2 s) + a (X.δ 0 s))
    (hb : ∀ s : X _⦋2⦌, b (X.δ 1 s) = b (X.δ 2 s) + b (X.δ 0 s))
    (z : X _⦋3⦌) :
    product X a b (X.δ 0 z) - product X a b (X.δ 1 z) +
      product X a b (X.δ 2 z) - product X a b (X.δ 3 z) = 0 := by
  have e₀ : X.δ 0 (X.δ 1 z) = X.δ 0 (X.δ 0 z) :=
    X.δ_comp_δ_apply (i := 0) (j := 0) (by decide) z
  have e₁ : X.δ 2 (X.δ 1 z) = X.δ 1 (X.δ 3 z) :=
    (X.δ_comp_δ_apply (i := 1) (j := 2) (by decide) z).symm
  have e₂ : X.δ 2 (X.δ 2 z) = X.δ 2 (X.δ 3 z) :=
    (X.δ_comp_δ_apply (i := 2) (j := 2) (by decide) z).symm
  have e₃ : X.δ 0 (X.δ 2 z) = X.δ 1 (X.δ 0 z) :=
    X.δ_comp_δ_apply (i := 0) (j := 1) (by decide) z
  have e₄ : X.δ 0 (X.δ 3 z) = X.δ 2 (X.δ 0 z) :=
    X.δ_comp_δ_apply (i := 0) (j := 2) (by decide) z
  unfold product
  rw [e₀,e₁,e₂,e₃,ha,hb,e₄]
  ring
end SingularTest
noncomputable section
namespace SingularTest
open AlgebraicTopology Simplicial
abbrev F := ModuleCat.of (ZMod 3) (ZMod 3)
variable (X : SSet.{0})
def tri (a : X _⦋2⦌) : (X.chainComplex F).X 2 :=
  (X.ιChainComplex (R := F) a).hom (1 : ZMod 3)
def pairing (f : (X _⦋2⦌) → ZMod 3) : (X.chainComplex F).X 2 ⟶ F :=
  Sigma.desc (fun a : X _⦋2⦌ => f a • 𝟙 F)
lemma generator (f : (X _⦋2⦌) → ZMod 3) (a : X _⦋2⦌) :
    X.ιChainComplex a ≫ pairing X f = f a • 𝟙 F :=
  Sigma.ι_comp_desc (f := fun _ : X _⦋2⦌ => F) _ a
lemma pairing_tri (f : (X _⦋2⦌) → ZMod 3) (a : X _⦋2⦌) :
    (pairing X f).hom (tri X a) = f a := by
  have h := congrArg (fun u : F ⟶ F => u.hom (1 : ZMod 3)) (generator X f a)
  change (pairing X f).hom (tri X a) = f a * 1 at h
  exact h.trans (mul_one _)
lemma kills (f : (X _⦋2⦌) → ZMod 3) (hf : ∀ τ : X _⦋3⦌,
    f (X.δ 0 τ) - f (X.δ 1 τ) + f (X.δ 2 τ) - f (X.δ 3 τ) = 0) :
    (X.chainComplex F).d 3 2 ≫ pairing X f = 0 := by
  apply SSet.chainComplex_hom_ext (X := X) (R := F)
  intro τ
  erw [← assoc,SSet.ιChainComplex_d,sum_comp,comp_zero]
  simp only [Preadditive.zsmul_comp,generator]
  norm_num [Fin.sum_univ_succ]
  have h := congrArg (fun a : ZMod 3 => a • 𝟙 F) (hf τ)
  simp only [neg_smul,add_smul,zero_smul,sub_eq_add_neg,add_assoc] at h
  exact h
lemma evaluate (f : (X _⦋2⦌) → ZMod 3) (hf : ∀ τ : X _⦋3⦌,
    f (X.δ 0 τ) - f (X.δ 1 τ) + f (X.δ 2 τ) - f (X.δ 3 τ) = 0)
    (a b : X _⦋2⦌) (h : tri X a - tri X b ∈ LinearMap.range ((X.chainComplex F).d 3 2).hom) :
    f a = f b := by
  obtain ⟨c,hc⟩ := h
  have h0 := congrArg (fun u : (X.chainComplex F).X 3 ⟶ F => u.hom c) (kills X f hf)
  change (pairing X f).hom (((X.chainComplex F).d 3 2).hom c) = 0 at h0
  rw [hc,map_sub,pairing_tri,pairing_tri] at h0
  exact sub_eq_zero.mp h0
end SingularTest
namespace Chiral
open Exterior Exterior.Singular SingularTest CapHomology.RealHandle
open AlgebraicTopology Simplicial LensTower.Cyclic
def Filled {X : Type} [TopologicalSpace X] (s : Sq X) : Prop :=
  tri (S X) (lower s) - tri (S X) (upper s) ∈ LinearMap.range (((S X).chainComplex F).d 3 2).hom
lemma stokes {X : Type} [TopologicalSpace X] (s : Sq X) (h : Filled s)
    (a b : Weight X) : a.cup b s = 0 := by
  have he := evaluate (S X) _
    (tetrahedron (S X) (a.w ∘ edge) (b.w ∘ edge) (triangle a) (triangle b))
    (lower s) (upper s) h
  simp only [product,Function.comp_apply,edges] at he
  exact sub_eq_zero.mpr he
end Chiral
namespace Exterior.Singular
open AlgebraicTopology Simplicial SingularTest
variable {X : Type} [TopologicalSpace X]
lemma edge_inj : Injective (edge (X := X)) := by
  intro b c h
  apply (TopCat.toSSetObjEquiv (TopCat.of X) _).injective
  ext z
  obtain ⟨t,rfl⟩ := Convexity.StdSimplex.homeomorphI.symm.surjective z
  exact congr_fun h t
lemma torus_cycle (s : Sq X) (hh : horiz s 0 = horiz s 1) (hv : vert s 0 = vert s 1) :
    tri (S X) (lower s) - tri (S X) (upper s) ∈
      LinearMap.ker (((S X).chainComplex F).d 2 1).hom := by
  have h₀ : (S X).δ 0 (lower s) = (S X).δ 2 (upper s) :=
    edge_inj (by simp only [edges,hv])
  have h₁ : (S X).δ 1 (lower s) = (S X).δ 1 (upper s) :=
    edge_inj (by simp only [edges])
  have h₂ : (S X).δ 2 (lower s) = (S X).δ 0 (upper s) :=
    edge_inj (by simp only [edges,hh])
  have eq : (S X).ιChainComplex (lower s) ≫ ((S X).chainComplex F).d 2 1 =
      (S X).ιChainComplex (upper s) ≫ ((S X).chainComplex F).d 2 1 := by
    erw [SSet.ιChainComplex_d,SSet.ιChainComplex_d]
    norm_num [Fin.sum_univ_succ]
    rw [h₀,h₁,h₂]
    abel
  rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
  exact congrArg (fun u : F ⟶ ((S X).chainComplex F).X 1 => u.hom (1 : ZMod 3)) eq
open CapHomology.RealHandle (point)
variable (j : C(S1 × S1,X)) (r : Path point point)
lemma torus_horiz : horiz (Dual.torus j r) 0 = horiz (Dual.torus j r) 1 := by
  ext t
  change j (r 0,r t) = j (r 1,r t)
  rw [r.source,r.target]
lemma torus_vert : vert (Dual.torus j r) 0 = vert (Dual.torus j r) 1 := by
  ext t
  change j (r t,r 0) = j (r t,r 1)
  rw [r.source,r.target]
end Exterior.Singular
namespace ModHom
open AlgebraicTopology Simplicial
section
abbrev V := ModuleCat.{0} (ZMod 3)
abbrev Chain := ChainComplex V ℕ
abbrev Q := ModuleCat.of (ZMod 3) (ZMod 3)
abbrev singular : TopCat.{0} ⥤ Chain := (singularChainComplexFunctor V).obj Q
abbrev chains (X : TopCat.{0}) : Chain := singular.obj X
abbrev chainOf (X : Type) [TopologicalSpace X] := chains (TopCat.of X)
abbrev homologyOf (X : Type) [TopologicalSpace X] := (chainOf X).homology
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
export CapHomology.Coefficients (homol_comp contractibleHomol)
abbrev homologyIso (e : X ≃ₕ Y) :=
  CapHomology.Coefficients.homologyIso Q e
end
export CapHomology (glueSequence glueExact sumZero)
def push_two {L W E : TopCat.{0}} (i : L ⟶ W) (j : L ⟶ E) [Mono i]
    [ContractibleSpace W] [ContractibleSpace E] :
    (pushout (singular.map i) (singular.map j)).homology 2 ≅ (chains L).homology 1 :=
  (glueExact (singular.map i) (singular.map j)).δIso 2 1 rfl
    (sumZero 2 (contractibleHomol Q W 2 (by decide)) (contractibleHomol Q E 2 (by decide)))
    (sumZero 1 (contractibleHomol Q W 1 one_ne_zero) (contractibleHomol Q E 1 one_ne_zero))
namespace Cuts
export CapHomology.Cuts (puncture into)
end Cuts
end ModHom
namespace ModHom.OpenCover
open AlgebraicTopology Simplicial
variable {X : Type} [TopologicalSpace X] (U V : Set X)
export CapHomology.OpenCover (left right into)
def comparison :
    pushout (singular.map (left U V)) (singular.map (right U V)) ⟶ chainOf X :=
  pushout.desc (singular.map (into U)) (singular.map (into V)) (by
    rw [← singular.map_comp, ← singular.map_comp]
    rfl)
abbrev small := pushout (singular.map (left U V)) (singular.map (right U V))
lemma iso (hU : IsOpen U) (hV : IsOpen V) (cov : U ∪ V = Set.univ) (n : ℕ) :
    IsIso (homologyMap (comparison U V) n) :=
  openCover_iso Q (X := TopCat.of X) U V hU hV cov (comparison U V)
    (pushout.inl_desc _ _ _) (pushout.inr_desc _ _ _) n
lemma epi (hU : IsOpen U) (hV : IsOpen V) (cov : U ∪ V = Set.univ) :
    Epi (homologyMap (comparison U V) 2) := by
  have := iso U V hU hV cov 2
  infer_instance
lemma mono (hU : IsOpen U) (hV : IsOpen V) (cov : U ∪ V = Set.univ) :
    Mono (homologyMap (comparison U V) 2) := by
  have := iso U V hU hV cov 2
  infer_instance
end ModHom.OpenCover
namespace Heegaard
open LensTower DiskCaps Metric Set NormedSpace
def ninth (i : Fin 2) : L9 → ℂ := Quotient.lift (fun x : S3 => (x.val i)^9) (by
  intro x y h
  obtain ⟨g,rfl⟩ := (show ∃ g : G, g • y = x from h)
  simp only [smul_coord,mul_pow,LensBranch.root_pow,one_mul])
lemma ninth_cont (i : Fin 2) : Continuous (ninth i) := by unfold ninth; fun_prop
def mixed (i j : Fin 2) : L9 → ℂ := Quotient.lift
    (fun x : S3 => x.val j * (x.val i)^8) (by
  intro x y h
  obtain ⟨g,rfl⟩ := (show ∃ g : G, g • y = x from h)
  simp only [smul_coord]
  calc
    _ = (g.val : ℂ)^9 * (y.val j * (y.val i)^8) := by ring
    _ = _ := by rw [LensBranch.root_pow,one_mul])
lemma mixed_cont (i j : Fin 2) : Continuous (mixed i j) := by unfold mixed; fun_prop
def solid (i : Fin 2) := {x : L9 | ninth i x ≠ 0}
lemma solid_open (i : Fin 2) : IsOpen (solid i) :=
  isOpen_ne_fun (ninth_cont i) continuous_const
lemma mem_solid (i : Fin 2) (x : S3) : q9 x ∈ solid i ↔ x.val i ≠ 0 := by
  change x.val i ^ 9 ≠ 0 ↔ _
  simp
def phase (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨NormedSpace.normalize z,mem_sphere_zero_iff_norm.mpr (norm_normalize hz)⟩
def chart (i j : Fin 2) (x : ↥(solid i)) : Circle × ℂ :=
  (phase (ninth i x) x.prop, mixed i j x / ninth i x)
lemma chart_cont (i j : Fin 2) : Continuous (chart i j) := by
  have h := (ninth_cont i).comp (continuous_subtypeVal (p := (· ∈ solid i)))
  have hn : ∀ x : ↥(solid i), ninth i x ≠ 0 := fun x => x.prop
  exact (((h.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (hn x))).smul h).subtype_mk _).prodMk
    (((mixed_cont i j).comp continuous_subtypeVal).div h hn)
lemma chart_ratio (i j : Fin 2) (x : S3) (h : q9 x ∈ solid i) :
    (chart i j ⟨q9 x,h⟩).2 = x.val j / x.val i := by
  have hi := (mem_solid _ _).mp h
  change x.val j * x.val i ^ 8 / x.val i ^ 9 = _
  field_simp
lemma chart_inj {i j : Fin 2} (hij : i ≠ j) : Injective (chart i j) := by
  rintro ⟨u,hu⟩ ⟨v,hv⟩ e
  obtain ⟨x,rfl⟩ := covering9.toIsQuotientMap.surjective u
  obtain ⟨y,rfl⟩ := covering9.toIsQuotientMap.surjective v
  have er := congrArg Prod.snd e
  have hx := (mem_solid _ _).mp hu
  have hy := (mem_solid _ _).mp hv
  rw [chart_ratio,chart_ratio,div_eq_div_iff hx hy] at er
  let g := x.val i / y.val i
  have hg : g • y.val = x.val := by
    ext k
    change g * y.val k = x.val k
    rcases (by omega : k = i ∨ k = j) with rfl|rfl
    · exact div_mul_cancel₀ _ hy
    · unfold g
      rw [div_mul_eq_mul_div,mul_comm,← er,mul_div_cancel_right₀ _ hy]
  have hn := congrArg norm hg
  rw [norm_smul,mem_sphere_zero_iff_norm.mp y.prop,
    mem_sphere_zero_iff_norm.mp x.prop,mul_one] at hn
  have ep := congrArg (fun p : Circle × ℂ => (p.1 : ℂ)) e
  change NormedSpace.normalize (x.val i ^ 9) = NormedSpace.normalize (y.val i ^ 9) at ep
  rw [← hg,PiLp.smul_apply,smul_eq_mul,mul_pow] at ep
  simp only [NormedSpace.normalize,norm_mul,norm_pow,hn,one_pow,one_mul] at ep
  have h9 : g ^ 9 = 1 := (mul_eq_right₀ (pow_ne_zero _ hy)).mp
    (smul_right_injective ℂ (inv_ne_zero (pow_ne_zero 9 (norm_ne_zero_iff.mpr hy))) ep)
  exact Subtype.ext (covering9.apply_eq_iff_mem_orbit.mpr
    ⟨rootsOfUnity.mkOfPowEq _ h9,Subtype.ext hg⟩)
def vector (i : Fin 2) : ℂ → V := if i = 0 then southV else northV
lemma vector_head (i : Fin 2) (z : ℂ) : vector i z i = 1 := by
  fin_cases i <;> rfl
lemma vector_tail {i j : Fin 2} (h : i ≠ j) (z : ℂ) : vector i z j = z := by
  fin_cases i <;> fin_cases j <;> first | contradiction | rfl
lemma vector_ne (i : Fin 2) (z : ℂ) : vector i z ≠ 0 := by
  intro e
  have := vector_head i z
  rw [e] at this
  exact zero_ne_one (α := ℂ) this
def base (i : Fin 2) (z : ℂ) : S3 := unit _ (vector_ne i z)
lemma base_cont (i : Fin 2) : Continuous (base i) := by
  fin_cases i
  · exact south_cont
  · exact north_cont
def rotated (i : Fin 2) (g : Circle) (z : ℂ) : S3 :=
  ⟨(g : ℂ) • (base i z).val, by
    rw [mem_sphere_zero_iff_norm, norm_smul, g.norm_coe, one_mul]
    exact mem_sphere_zero_iff_norm.mp (base i z).prop⟩
lemma rotated_cont (i : Fin 2) : Continuous (fun p : Circle × ℂ => rotated i p.1 p.2) :=
  subtype_mk ((continuous_subtypeVal.comp continuous_fst).smul
    ((base_cont i).comp continuous_snd).subtypeVal) _
lemma rotated_apply (i k : Fin 2) (g : Circle) (z : ℂ) :
    (rotated i g z).val k = (g : ℂ) * ((‖vector i z‖ : ℂ)⁻¹ * vector i z k) := by
  change (g : ℂ) * (unit _ (vector_ne i z)).val k = _
  rw [unit_apply]
lemma rotated_mem (i : Fin 2) (g : Circle) (z : ℂ) : q9 (rotated i g z) ∈ solid i := by
  rw [mem_solid,rotated_apply,vector_head,mul_one]
  exact mul_ne_zero (g.coe_ne_zero) (inv_ne_zero (ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr (vector_ne i z))))
lemma chart_phase (i : Fin 2) (g : Circle) (z : ℂ) :
    phase (ninth i (q9 (rotated i g z))) (rotated_mem i g z) = g^9 := by
  apply Circle.ext
  change NormedSpace.normalize ((rotated i g z).val i ^ 9) = _
  have hn := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (vector_ne i z))
  simp only [rotated_apply,vector_head,mul_one,NormedSpace.normalize,norm_pow,norm_mul,
    g.norm_coe,norm_inv,norm_real,norm_of_nonneg (norm_nonneg _),
    Complex.real_smul,ofReal_inv,Circle.coe_pow,mul_pow]
  field_simp
  rw [Complex.ofReal_div,ofReal_one,ofReal_pow]
  field_simp
def sheet (i : Fin 2) (p : Circle × ℂ) : ↥(solid i) :=
  ⟨q9 (rotated i p.1 p.2),rotated_mem _ _ _⟩
lemma sheet_cont (i : Fin 2) : Continuous (sheet i) :=
  (covering9.toIsQuotientMap.continuous.comp (rotated_cont i)).subtype_mk _
lemma chart_sheet {i j : Fin 2} (h : i ≠ j) (g : Circle) (z : ℂ) :
    chart i j (sheet i (g,z)) = (g^9,z) := by
  apply Prod.ext (chart_phase i g z)
  change (chart i j ⟨q9 (rotated i g z),rotated_mem i g z⟩).2 = z
  rw [chart_ratio,rotated_apply,rotated_apply,vector_head,vector_tail h,mul_one]
  have hn := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (vector_ne i z))
  have hg := g.coe_ne_zero
  field_simp
lemma ninth_pow_quot : IsQuotientMap (fun g : Circle => g^9) :=
  (Circle.isQuotientCoveringMap_npow 9).toIsQuotientMap
lemma chart_bij {i j : Fin 2} (h : i ≠ j) : Bijective (chart i j) := by
  refine ⟨chart_inj h, ?_⟩
  rintro ⟨g,z⟩
  obtain ⟨a,rfl⟩ := ninth_pow_quot.surjective g
  exact ⟨_, chart_sheet h a z⟩
def coordinates {i j : Fin 2} (h : i ≠ j) : ↥(solid i) ≃ₜ Circle × ℂ := by
  let e := Equiv.ofBijective _ (chart_bij h)
  refine ⟨e,chart_cont _ _,ninth_pow_quot.continuous_lift_prod_left ?_⟩
  refine (sheet_cont i).congr ?_
  rintro ⟨g,z⟩
  exact e.eq_symm_apply.mpr (chart_sheet h g z)
def pole := q9 (north 0)
def slit : Set L9 := Subtype.val '' {x : ↥(solid 1) | (chart 1 0 x).1 ≠ 1}
lemma slit_open : IsOpen slit :=
  (solid_open 1).isOpenMap_subtypeVal _ (isOpen_ne_fun (chart_cont 1 0).fst continuous_const)
lemma slit_sub : slit ⊆ solid 1 := by
  rintro _ ⟨x,_,rfl⟩
  exact x.prop
lemma mem_slit (x : ↥(solid 1)) : x.val ∈ slit ↔ (chart 1 0 x).1 ≠ 1 := by
  constructor
  · rintro ⟨y,hy,e⟩
    exact (Subtype.ext e : y = x) ▸ (show (chart 1 0 y).1 ≠ 1 from hy)
  · exact fun h => ⟨x,h,rfl⟩
lemma mem_first (x : ↥(solid 1)) : x.val ∈ solid 0 ↔ (chart 1 0 x).2 ≠ 0 := by
  rcases x with ⟨u,hu⟩
  obtain ⟨y,rfl⟩ := covering9.toIsQuotientMap.surjective u
  change q9 y ∈ solid 0 ↔ _
  rw [mem_solid, chart_ratio]
  have hy := (mem_solid _ _).mp hu
  simp [hy]
lemma union_solid : solid 0 ∪ solid 1 = univ := by
  refine eq_univ_of_forall ?_
  intro u
  obtain ⟨x,rfl⟩ := covering9.toIsQuotientMap.surjective u
  rw [mem_union,mem_solid,mem_solid]
  by_contra! h
  apply vne x
  ext i
  fin_cases i
  · exact h.1
  · exact h.2
lemma pole_eq : pole = (sheet 1 (1,0)).val := by
  apply congrArg q9
  apply Subtype.ext
  change (north 0).val = (1 : ℂ) • (north 0).val
  rw [one_smul]
lemma chart_pole (x : ↥(solid 1)) : x.val = pole ↔ chart 1 0 x = (1,0) := by
  rw [pole_eq, ← Subtype.ext_iff, ← (chart_inj (by decide : (1 : Fin 2) ≠ 0)).eq_iff,
    chart_sheet (by decide : (1 : Fin 2) ≠ 0),one_pow]
lemma union_slit : solid 0 ∪ slit = {pole}ᶜ := by
  ext u
  by_cases hu : u ∈ solid 1
  · let x : ↥(solid 1) := ⟨u,hu⟩
    change (x.val ∈ solid 0 ∨ x.val ∈ slit) ↔ ¬x.val = pole
    rw [mem_first,mem_slit,chart_pole,Prod.ext_iff]
    tauto
  · have hm : u ∈ solid 0 := (show u ∈ solid 0 ∪ solid 1 by rw [union_solid]; trivial).resolve_right hu
    have hn : u ≠ pole := by
      intro e
      rw [e,pole_eq] at hu
      exact hu (sheet 1 (1,0)).prop
    exact iff_of_true (Or.inl hm) hn
abbrev Cut := ({1}ᶜ : Set Circle)
abbrev Tilt := ({0}ᶜ : Set ℂ)
abbrev Narrow := solid 0 ∩ slit
abbrev Wide := solid 0 ∩ solid 1
def northChart := coordinates (by decide : (1 : Fin 2) ≠ 0)
def rectangular (S : Set L9) (T : Set Circle) (D : Set ℂ)
    (sub : S ⊆ solid 1) (hr : ∀ x : ↥(solid 1),
      x.val ∈ S ↔ (chart 1 0 x).1 ∈ T ∧ (chart 1 0 x).2 ∈ D) :
    ↥S ≃ₜ ↥T × ↥D := by
  let a := (FreePlug.A2.inside sub).symm
  let b : {x : ↥(solid 1) // x.val ∈ S} ≃ₜ ↥(T ×ˢ D) := northChart.subtype hr
  exact (a.trans b).trans (Homeomorph.Set.prod T D)
def slitChart : ↥slit ≃ₜ ↥Cut × ↥(univ : Set ℂ) :=
  rectangular _ _ _ slit_sub (fun x => by rw [mem_slit]; exact (and_iff_left trivial).symm)
def narrowChart : ↥Narrow ≃ₜ ↥Cut × ↥Tilt :=
  rectangular _ _ _ (inter_subset_right.trans slit_sub) (fun x => by
    rw [mem_inter_iff,mem_first,mem_slit]; exact and_comm)
def wideChart : ↥Wide ≃ₜ ↥(univ : Set Circle) × ↥Tilt :=
  rectangular _ _ _ inter_subset_right (fun x => by
    rw [mem_inter_iff,mem_first,and_iff_left x.prop]
    exact (and_iff_right trivial).symm)
end Heegaard
namespace Puncture
open CapHomology PiHandle
lemma avoid : ContractibleSpace ↥({1}ᶜ : Set Circle) := by
  let a : SphereCuts.unit ℂ := (1 : Circle)
  let : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  exact (SphereCuts.chart 1 a).contractibleSpace
end Puncture
namespace Dual.Filling
open CapHomology.RealHandle LensTower
open CapHomology.Cuts
variable {X : Type} [TopologicalSpace X] {D : Polar} {j : C(S1 × S1,X)} (F : Filling D j)
def solid : C((S1 × S1) × I,L9) :=
  ⟨fun z => F.a ((0,D.q (z.1.1,z.2)),z.1.2),by fun_prop⟩
lemma solid_eq (s t s' t' : S1) (r r' : I) :
    F.solid ((s,t),r) = F.solid ((s',t'),r') ↔
    (r = r' ∧ (r = 0 ∨ s = s')) ∧ t = t' := by
  change F.a ((0,D.q (s,r)),t) = F.a ((0,D.q (s',r')),t') ↔ _
  rw [F.emb.injective.eq_iff]
  simp only [Prod.mk.injEq,true_and,D.eq]
def glue : C(X ⊕ ((S1 × S1) × I),L9) :=
  ⟨_, F.i.continuous.sumElim F.solid.continuous⟩
lemma quotGlue [CompactSpace X] : IsQuotientMap F.glue := by
  apply F.glue.continuous.isClosedMap.isQuotientMap F.glue.continuous
  intro y
  rcases F.cover y with ⟨x,rfl⟩ | ⟨⟨⟨k,d⟩,t⟩,rfl⟩
  · exact ⟨.inl x,rfl⟩
  · obtain ⟨⟨s,r⟩,rfl⟩ := D.onto d
    rw [show k = 0 from Subsingleton.elim _ _]
    exact ⟨.inr ((s,t),r),rfl⟩
def core : C(S1,L9) := ⟨fun t => F.solid ((point,t),0),by fun_prop⟩
def slice : C(Disk,L9) := ⟨fun d => F.a ((0,d),point),by fun_prop⟩
def p : L9 := F.core point
def U : Set (puncture F.p) := Subtype.val ⁻¹' (Set.range F.core)ᶜ
def V : Set (puncture F.p) := Subtype.val ⁻¹' ((Set.range F.i)ᶜ ∩ (Set.range F.slice)ᶜ)
lemma openU : IsOpen F.U :=
  (isCompact_range F.core.continuous).isClosed.isOpen_compl.preimage continuous_subtypeVal
lemma openV [CompactSpace X] : IsOpen F.V :=
  ((isCompact_range F.i.continuous).isClosed.isOpen_compl.inter
    (isCompact_range F.slice.continuous).isClosed.isOpen_compl).preimage continuous_subtypeVal
lemma exterior_off (x : X) : F.i x ∉ Set.range F.core := by
  rintro ⟨t,h⟩
  exact zero_ne_one ((F.seam x point t 0).mp h.symm).2
lemma solid_off (s t : S1) (r : I) :
    F.solid ((s,t),r) ∉ Set.range F.core ↔ 0 < r := by
  constructor
  · intro h
    apply lt_of_le_of_ne (show (0 : I) ≤ r from unitInterval.nonneg r)
    intro hr
    exact h ⟨t,(F.solid_eq point t s t 0 r).mpr ⟨⟨hr,Or.inl rfl⟩,rfl⟩⟩
  · rintro hr ⟨u,h⟩
    exact hr.ne ((F.solid_eq point u s t 0 r).mp h).1.1
lemma solid_inner (s t : S1) (r : I) :
    F.solid ((s,t),r) ∈ ((Set.range F.i)ᶜ ∩ (Set.range F.slice)ᶜ) ↔
    r < 1 ∧ t ≠ point := by
  constructor
  · rintro ⟨h,k⟩
    constructor
    · apply lt_of_le_of_ne (show r ≤ (1 : I) from unitInterval.le_one r)
      intro hr
      exact h ⟨j (s,t),(F.seam _ s t r).mpr ⟨rfl,hr⟩⟩
    · rintro rfl
      exact k ⟨D.q (s,r),rfl⟩
  · rintro ⟨hr,ht⟩
    constructor
    · rintro ⟨x,h⟩
      exact hr.ne ((F.seam x s t r).mp h).2
    · rintro ⟨d,h⟩
      exact ht (congrArg Prod.snd (F.emb.injective h.symm))
lemma union : F.U ∪ F.V = Set.univ := by
  ext y
  refine iff_true_intro ?_
  by_cases h : y.val ∈ Set.range F.core
  · obtain ⟨t,he⟩ := h
    right
    change y.val ∈ ((Set.range F.i)ᶜ ∩ (Set.range F.slice)ᶜ)
    rw [← he]
    exact (F.solid_inner point t 0).mpr ⟨zero_lt_one,fun ht =>
      y.property (he.symm.trans (congrArg F.core ht))⟩
  · exact Or.inl h
end Dual.Filling
namespace ModHom
open AlgebraicTopology
open CapHomology (S1 ZeroSphere card_two punctureToZeroSphere)
open CapHomology.SphereCuts
lemma circleOverlapZero (a : S1) :
    IsZero (homologyOf ↥(({a}ᶜ ∩ {-a}ᶜ : Set S1)) 1) := by
  have : Fact (finrank ℝ (R 2) = 1 + 1) := ⟨by simp [R]⟩
  let e := (CapHomology.Mesh.overlapHomeo a (-a)).toHomotopyEquiv.trans
    ((overlapChart 1 a).toHomotopyEquiv.trans punctureToZeroSphere)
  have : Finite ZeroSphere := Nat.finite_of_card_ne_zero (by rw [card_two]; decide)
  have : TotallyDisconnectedSpace (TopCat.of ZeroSphere) :=
    inferInstanceAs (TotallyDisconnectedSpace ZeroSphere)
  exact (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace V 1 Q
    (TopCat.of ZeroSphere) one_ne_zero).of_iso (homologyIso e 1)
lemma circleZero : IsZero (homologyOf S1 2) := by
  let a := CapHomology.RealHandle.point
  let U := ({a}ᶜ : Set S1)
  let V := ({-a}ᶜ : Set S1)
  have : Fact (finrank ℝ (R 2) = 1 + 1) := ⟨by simp [R]⟩
  have : ContractibleSpace ↥U := (chart 1 a).contractibleSpace
  have : ContractibleSpace ↥V := (chart 1 (-a)).contractibleSpace
  have h : U ∪ V = Set.univ := CapHomology.Mesh.cover a
  have := OpenCover.epi U V isClosed_singleton.isOpen_compl isClosed_singleton.isOpen_compl h
  exact IsZero.of_epi (homologyMap (OpenCover.comparison U V) 2)
    ((circleOverlapZero a).of_iso (push_two (OpenCover.left U V) (OpenCover.right U V)))
end ModHom
namespace Puncture
section
open ModHom
section Glue
variable {A B C D E F : Chain} {i : A ⟶ B} {j : A ⟶ C} {k : D ⟶ E} {l : D ⟶ F}
    (a : A ⟶ D) (b : B ⟶ E) (c : C ⟶ F) (hi : i ≫ b = a ≫ k) (hj : j ≫ c = a ≫ l)
def glueMap : pushout i j ⟶ pushout k l :=
  pushout.desc (b ≫ pushout.inl _ _) (c ≫ pushout.inr _ _) (by
    rw [← assoc,hi,assoc,pushout.condition,← assoc,← hj,
      assoc])
lemma glueMap_inl : pushout.inl i j ≫ glueMap a b c hi hj = b ≫ pushout.inl k l :=
  pushout.inl_desc _ _ _
lemma glueMap_inr : pushout.inr i j ≫ glueMap a b c hi hj = c ≫ pushout.inr k l :=
  pushout.inr_desc _ _ _
def glueMorphism : glueSequence i j ⟶ glueSequence k l := by
  refine ShortComplex.homMk a (biprod.map b c) (glueMap a b c hi hj) ?_ ?_
  · change a ≫ biprod.lift k (-l) = biprod.lift i (-j) ≫ biprod.map b c
    apply biprod.hom_ext
    · rw [assoc,biprod.lift_fst,assoc,biprod.map_fst,
        ← assoc,biprod.lift_fst,hi]
    · rw [assoc,biprod.lift_snd,assoc,biprod.map_snd,
        ← assoc,biprod.lift_snd,neg_comp,comp_neg,hj]
  · change biprod.map b c ≫ biprod.desc (pushout.inl k l) (pushout.inr k l) =
      biprod.desc (pushout.inl i j) (pushout.inr i j) ≫ glueMap a b c hi hj
    apply biprod.hom_ext'
    · rw [← assoc,biprod.inl_map,assoc,biprod.inl_desc,
        ← assoc,biprod.inl_desc,glueMap_inl]
    · rw [← assoc,biprod.inr_map,assoc,biprod.inr_desc,
        ← assoc,biprod.inr_desc,glueMap_inr]
lemma glueMap_mono [Mono i] [Mono k] (hB : IsZero (B.homology 2))
    (hC : IsZero (C.homology 2)) (ha : Mono (homologyMap a 1)) :
    Mono (homologyMap (glueMap a b c hi hj) 2) := by
  have s := glueExact i j
  have t := glueExact k l
  have sm := s.mono_δ 2 1 rfl (sumZero 2 hB hC)
  have he := HomologySequence.δ_naturality (glueMorphism a b c hi hj) s t 2 1 rfl
  change s.δ 2 1 rfl ≫ homologyMap a 1 =
    homologyMap (glueMap a b c hi hj) 2 ≫ t.δ 2 1 rfl at he
  refine @mono_of_mono _ _ _ _ _ (homologyMap (glueMap a b c hi hj) 2) (t.δ 2 1 rfl) ?_
  rw [← he]
  exact @mono_comp _ _ _ _ _ _ sm _ ha
lemma glueLeft_mono (i : A ⟶ B) (j : A ⟶ C) [Mono i] (hA : IsZero (A.homology 2)) :
    Mono (homologyMap (pushout.inl i j) 2) := by
  have s := glueExact i j
  have hm : Mono (homologyMap (glueSequence i j).g 2) :=
    (s.homology_exact₂ 2).mono_g (hA.eq_of_src _ _)
  have h : Mono (homologyMap (biprod.inl : B ⟶ B ⊞ C) 2) := by
    have : Mono (homologyMap (biprod.inl : B ⟶ B ⊞ C) 2 ≫ homologyMap biprod.fst 2) := by
      rw [← homologyMap_comp,biprod.inl_fst,homologyMap_id]
      infer_instance
    exact mono_of_mono _ (homologyMap biprod.fst 2)
  have eq : biprod.inl ≫ biprod.desc (pushout.inl i j) (pushout.inr i j) =
      pushout.inl i j := biprod.inl_desc _ _
  rw [← eq, homologyMap_comp]
  exact @mono_comp _ _ _ _ _ _ h _ hm
end Glue
lemma mono_descends {A B C : ModHom.V} (u : A ⟶ B) (v : B ⟶ C)
    (e : Epi u) (h : Mono (u ≫ v)) : Mono v := by
  apply (ModuleCat.mono_iff_injective _).mpr
  intro x y hxy
  obtain ⟨x,rfl⟩ := (ModuleCat.epi_iff_surjective u).mp e x
  obtain ⟨y,rfl⟩ := (ModuleCat.epi_iff_surjective u).mp e y
  exact congrArg u.hom (((ModuleCat.mono_iff_injective _).mp h) hxy)
end
section
open ModHom ModHom.OpenCover
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (U V : Set X) (S T : Set Y)
lemma into_mono (mono : Mono (homologyMap (comparison U V) 2))
    (h : IsZero (homologyOf ↥(U ∩ V) 2)) :
    Mono (homologyMap (singular.map (into U)) 2) := by
  have hm := glueLeft_mono (singular.map (left U V)) (singular.map (right U V)) h
  have e : pushout.inl (singular.map (left U V)) (singular.map (right U V)) ≫
      comparison U V = singular.map (into U) := pushout.inl_desc _ _ _
  rw [← e,homologyMap_comp]
  exact @mono_comp _ _ _ _ _ _ hm _ mono
def restrict {U : Set X} {S : Set Y} (f : C(X,Y)) (hf : Set.MapsTo f U S) : C(↥U,↥S) :=
  ⟨fun x => ⟨f x.val,hf x.prop⟩,(f.continuous.comp continuous_subtypeVal).subtype_mk _⟩
variable (f : C(X,Y)) (hf : Set.MapsTo f U S) (hg : Set.MapsTo f V T)
lemma nat_left :
    singular.map (left U V) ≫ singular.map (ofHom (restrict f hf)) =
    singular.map (ofHom (restrict f (hf.inter_inter hg))) ≫ singular.map (left S T) := by
  rw [← singular.map_comp,← singular.map_comp]
  rfl
lemma nat_right :
    singular.map (right U V) ≫ singular.map (ofHom (restrict f hg)) =
    singular.map (ofHom (restrict f (hf.inter_inter hg))) ≫ singular.map (right S T) := by
  rw [← singular.map_comp,← singular.map_comp]
  rfl
def mapSmall : small U V ⟶ small S T :=
  glueMap _ _ _ (nat_left U V S T f hf hg) (nat_right U V S T f hf hg)
lemma nat_small :
    comparison U V ≫ singular.map (ofHom f) = mapSmall U V S T f hf hg ≫ comparison S T := by
  apply pushout.hom_ext
  · rw [← assoc,comparison,pushout.inl_desc,← assoc,mapSmall,
      glueMap_inl,assoc,comparison,pushout.inl_desc,← singular.map_comp,
      ← singular.map_comp]
    rfl
  · rw [← assoc,comparison,pushout.inr_desc,← assoc,mapSmall,
      glueMap_inr,assoc,comparison,pushout.inr_desc,← singular.map_comp,
      ← singular.map_comp]
    rfl
lemma mv (hU : IsZero (homologyOf ↥U 2))
    (hV : IsZero (homologyOf ↥V 2))
    (epi : Epi (homologyMap (comparison U V) 2))
    (mono : Mono (homologyMap (comparison S T) 2))
    (hi : Mono (homologyMap (singular.map (ofHom (restrict f (hf.inter_inter hg)))) 1)) :
    Mono (homologyMap (singular.map (ofHom f)) 2) := by
  have h : Mono (homologyMap (mapSmall U V S T f hf hg) 2) :=
    glueMap_mono _ _ _ (nat_left U V S T f hf hg) (nat_right U V S T f hf hg) hU hV hi
  apply mono_descends _ _ epi
  rw [← homologyMap_comp,nat_small U V S T f hf hg,homologyMap_comp]
  exact @mono_comp _ _ _ _ _ _ h _ mono
end
end Puncture
namespace Heegaard
open LensTower Set
open ModHom ModHom.OpenCover
section
open FreePlug.A2 (inside contractRight)
abbrev Hole := ↥({pole}ᶜ : Set L9)
def incl : C(Hole,L9) := ⟨Subtype.val,continuous_subtypeVal⟩
lemma sub_solid : solid 0 ⊆ {pole}ᶜ := by rw [← union_slit]; exact subset_union_left
lemma sub_slit : slit ⊆ {pole}ᶜ := by rw [← union_slit]; exact subset_union_right
abbrev U := incl ⁻¹' solid 0
abbrev W := incl ⁻¹' slit
lemma open_cover : U ∪ W = univ := by
  rw [U,W, ← preimage_union,union_slit]
  exact eq_univ_of_forall (fun x => x.prop)
lemma zero_U : IsZero (homologyOf ↥U 2) :=
  circleZero.of_iso (homologyIso
    ((((inside sub_solid).trans (coordinates (by decide : (0 : Fin 2) ≠ 1))).toHomotopyEquiv.trans
      (contractRight _ _)).trans PiHandle.roundCircle.symm.toHomotopyEquiv) 2)
lemma zero_W : IsZero (homologyOf ↥W 2) := by
  let : ContractibleSpace ↥Cut := Puncture.avoid
  let : ContractibleSpace ↥(univ : Set ℂ) := (Homeomorph.Set.univ ℂ).contractibleSpace
  let : ContractibleSpace ↥W := ((inside sub_slit).trans slitChart).contractibleSpace
  exact contractibleHomol Q _ 2 (by decide)
lemma map_U : MapsTo incl U (solid 0) := fun _ h => h
lemma map_W : MapsTo incl W (solid 1) := fun _ h => slit_sub h
def forget : ↥(U ∩ W) ≃ₜ ↥Narrow :=
  inside (inter_subset_left.trans sub_solid : Narrow ⊆ {pole}ᶜ)
lemma mono_overlap : Mono (homologyMap
    (singular.map (ofHom (Puncture.restrict incl (map_U.inter_inter map_W)))) 1) := by
  let : ContractibleSpace ↥Cut := Puncture.avoid
  let e := ((forget.trans narrowChart).trans
    (Homeomorph.prodComm _ _)).toHomotopyEquiv.trans (contractRight _ _)
  let g : C(↥Wide,↥Tilt) := ⟨fun x => (wideChart x).2,wideChart.continuous.snd⟩
  refine @mono_of_mono _ _ _ _ _ _ (homologyMap (singular.map (ofHom g)) 1) ?_
  rw [← homologyMap_comp,← singular.map_comp]
  exact inferInstanceAs (Mono (homologyIso e 1).hom)
lemma mono_pole (h : Mono (homologyMap (comparison (solid 0) (solid 1)) 2)) :
    Mono (homologyMap (singular.map (into ({pole}ᶜ : Set L9))) 2) :=
  Puncture.mv U W (solid 0) (solid 1) incl map_U map_W zero_U zero_W
    (OpenCover.epi U W ((solid_open 0).preimage incl.continuous)
      (slit_open.preimage incl.continuous) open_cover) h mono_overlap
end
def punctureEquiv {p q : L9} (e : L9 ≃ₜ L9) (h : e p = q) :
    ↥({p}ᶜ : Set L9) ≃ₜ ↥({q}ᶜ : Set L9) :=
  e.subtype (fun x => by
    change x ≠ p ↔ e x ≠ q
    rw [← h,Ne,Ne,e.injective.eq_iff])
lemma mono (h : Mono (homologyMap (comparison (solid 0) (solid 1)) 2)) (p : L9) :
    Mono (homologyMap (singular.map (into ({p}ᶜ : Set L9))) 2) := by
  obtain ⟨e,he⟩ := Puncture.transitive p pole
  let f := punctureEquiv e he
  let u : TopCat.of L9 ⟶ TopCat.of L9 := ofHom ⟨e,e.continuous⟩
  let v := ofHom f.toHomotopyEquiv.toFun
  have nat : into ({p}ᶜ : Set L9) ≫ u = v ≫ into ({pole}ᶜ : Set L9) := rfl
  have : IsIso (homologyMap (singular.map v) 2) := (homologyIso f.toHomotopyEquiv 2).isIso_hom
  have hv : Mono (homologyMap (singular.map v) 2) := inferInstance
  refine @mono_of_mono _ _ _ _ _ _ (homologyMap (singular.map u) 2) ?_
  rw [← homologyMap_comp,← singular.map_comp,nat,singular.map_comp,homologyMap_comp]
  exact @mono_comp _ _ _ _ _ _ hv _ (mono_pole h)
end Heegaard
namespace Dual.Filling
open CapHomology.RealHandle LensTower
open CapHomology.Cuts
variable {X : Type} [TopologicalSpace X] {D : Polar} {j : C(S1 × S1,X)} (F : Filling D j)
def longitudeProj : C(S1 × S1,S1) := ⟨Prod.snd,continuous_snd⟩
def seamHtpy : ContinuousMap.Homotopy (F.core.comp longitudeProj) (F.i.comp j) := by
  refine ⟨⟨fun z => F.solid (z.2,z.1),F.solid.continuous.comp continuous_swap⟩,?_,?_⟩
  · rintro ⟨s,t⟩
    exact (F.solid_eq s t point t 0 0).mpr ⟨⟨rfl,Or.inl rfl⟩,rfl⟩
  · rintro ⟨s,t⟩
    exact ((F.seam (j (s,t)) s t 1).mpr ⟨rfl,rfl⟩).symm
end Dual.Filling
namespace ModHom
open AlgebraicTopology Simplicial
lemma cycle_maps_to_boundary {A B : Chain} (f : A ⟶ B) (n p q : ℕ)
    (hp : (ComplexShape.down ℕ).prev n = p) (hq : (ComplexShape.down ℕ).next n = q)
    (h : homologyMap f n = 0)
    (x : A.X n) (hx : x ∈ LinearMap.ker (A.d n q).hom) :
    (f.f n).hom x ∈ LinearMap.range (B.d p n).hom := by
  subst p q
  have e : A.iCycles n ≫ f.f n ≫ B.pOpcycles n = 0 := by
    rw [← assoc,← cyclesMap_i,assoc,← homology_π_ι,
      ← assoc,← homologyπ_naturality,h,comp_zero,zero_comp]
  have ee : (A.sc n).moduleCatLeftHomologyData.i ≫ f.f n ≫ B.pOpcycles n = 0 := by
    rw [← ShortComplex.moduleCatCyclesIso_inv_iCycles,assoc]
    change (A.sc n).moduleCatCyclesIso.inv ≫ A.iCycles n ≫ f.f n ≫ B.pOpcycles n = 0
    erw [e,comp_zero]
  apply ((B.sc n).moduleCat_pOpcycles_eq_zero_iff _).mp
  exact congrArg (fun u : (A.sc n).moduleCatLeftHomologyData.K ⟶ B.opcycles n =>
    u.hom ⟨x,hx⟩) ee
open SingularTest Exterior Exterior.Singular CapHomology.RealHandle
variable {X : Type} [TopologicalSpace X] {j : C(S1 × S1,X)}
lemma triangle_map (Y : Type) [TopologicalSpace Y] (g : C(Y,X)) (τ : (S Y) _⦋2⦌) :
    ((singular.map (ofHom g)).f 2).hom (tri (S Y) τ) =
      tri (S X) ((TopCat.toSSet.map (ofHom g)).app _ τ) := by
  have e := SSet.ι_chainComplexMap_f _ _ (TopCat.toSSet.map (ofHom g)) F τ
  exact congrArg (fun u : F ⟶ ((S X).chainComplex F).X 2 => u.hom (1 : ZMod 3)) e
lemma marked_zero (h : homologyMap (singular.map (ofHom j)) 2 = 0)
    (r : Path CapHomology.RealHandle.point CapHomology.RealHandle.point) : Chiral.Filled (Dual.torus j r) := by
  let k := idMap (S1 × S1)
  let s := Dual.torus k r
  have he := cycle_maps_to_boundary (singular.map (ofHom j)) 2 3 1
    ((ComplexShape.down ℕ).prev_eq' rfl) ((ComplexShape.down ℕ).next_eq' rfl) h _
    (torus_cycle s (torus_horiz k r) (torus_vert k r))
  erw [map_sub,triangle_map,triangle_map] at he
  exact he
end ModHom
namespace Dual.Filling
variable {X : Type} [TopologicalSpace X] {D : Polar} {j : C(S1 × S1,X)} (F : Filling D j)
section
open CapHomology.RealHandle LensTower
open CapHomology.Cuts
section
lemma partQuot {A B C' T : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C'] [TopologicalSpace T] {f : A → B} (hf : IsQuotientMap f)
    (i : C(T,B)) (hi : Injective i) {q : C' → T} (hc : Continuous q)
    (k : C' → A) (hk : IsOpenMap k) (comm : ∀ z, f (k z) = i (q z))
    (full : ∀ x y, f x = i y → ∃ z, k z = x) : IsQuotientMap q := by
  constructor
  · refine .of_isOpen_preimage_iff_isOpen fun s => ⟨fun hs => ?_, fun hs => hs.preimage hc⟩
    have eq : f ⁻¹' (i '' s) = k '' (q ⁻¹' s) := by
      ext x
      constructor
      · rintro ⟨y,hy,he⟩
        obtain ⟨z,rfl⟩ := full x y he.symm
        have h : q z = y := hi ((comm z).symm.trans he.symm)
        exact ⟨z,show q z ∈ s from h.symm ▸ hy, rfl⟩
      · rintro ⟨z,hz,rfl⟩
        exact ⟨q z,hz,(comm z).symm⟩
    have ho := hf.isCoinducing.isOpen_preimage.mp (eq.symm ▸ hk _ hs :
      IsOpen (f ⁻¹' (i '' s)))
    simpa only [Set.preimage_image_eq _ hi] using ho.preimage i.continuous
  · intro y
    obtain ⟨x,hx⟩ := hf.surjective (i y)
    obtain ⟨z,rfl⟩ := full x y hx
    exact ⟨z,hi ((comm z).symm.trans hx)⟩
def intoLens {p : L9} (S : Set (puncture p)) : C(↥S,L9) :=
  ⟨fun z => z.val.val, continuous_subtypeVal.comp continuous_subtypeVal⟩
lemma intoLens_inj {p : L9} (S : Set (puncture p)) : Injective (intoLens S) :=
  fun _ _ h => Subtype.ext (Subtype.ext h)
def away {x : L9} (h : x ∉ Set.range F.core) : ↥F.U :=
  ⟨⟨x,fun he => h ⟨point,Eq.symm he⟩⟩,h⟩
def base : C(X,↥F.U) :=
  ⟨fun x => F.away (F.exterior_off x), (F.i.continuous.subtype_mk _).subtype_mk _⟩
open CapHomology.RealHandle.Adjunction (Pos)
def shell : C((S1 × S1) × Pos,↥F.U) :=
  ⟨fun z => F.away ((F.solid_off z.1.1 z.1.2 z.2).mpr z.2.property),
    ((F.solid.continuous.comp
      (continuous_fst.prodMk continuous_snd.subtypeVal)).subtype_mk _).subtype_mk _⟩
def qU : C(X ⊕ ((S1 × S1) × Pos),↥F.U) :=
  ⟨_,F.base.continuous.sumElim F.shell.continuous⟩
lemma quotientU [CompactSpace X] : IsQuotientMap F.qU := by
  refine partQuot F.quotGlue (intoLens F.U) (intoLens_inj F.U) F.qU.continuous
    (Sum.map id (Prod.map id Subtype.val))
    (IsOpenMap.id.sumMap (IsOpenMap.id.prodMap isOpen_Ioi.isOpenMap_subtypeVal))
    (by rintro (x|x) <;> rfl) ?_
  rintro (x|⟨⟨s,t⟩,r⟩) y he
  · exact ⟨.inl x,rfl⟩
  · have h : F.solid ((s,t),r) ∉ Set.range F.core := by
      change F.glue (.inr ((s,t),r)) ∉ Set.range F.core
      rw [he]
      exact y.property
    exact ⟨.inr ((s,t),⟨r,(F.solid_off s t r).mp h⟩),rfl⟩
def preBack (j : C(S1 × S1,X)) : C(X ⊕ ((S1 × S1) × Pos),X) :=
  ⟨_,continuous_id.sumElim (j.continuous.comp continuous_fst)⟩
lemma factors : FactorsThrough (preBack j) F.qU := by
  rintro (x|⟨⟨s,t⟩,r⟩) (y|⟨⟨a,b⟩,u⟩) h
  · exact F.inj (congrArg (intoLens F.U) h)
  · exact ((F.seam x a b u).mp (congrArg (intoLens F.U) h)).1
  · exact ((F.seam y s t r).mp (congrArg (intoLens F.U) h.symm)).1.symm
  · obtain ⟨⟨_,hs⟩,ht⟩ := (F.solid_eq s t a b r u).mp (congrArg (intoLens F.U) h)
    exact congrArg j (Prod.ext (hs.resolve_left (ne_of_gt r.property)) ht)
variable [CompactSpace X]
def back : C(↥F.U,X) := F.quotientU.lift (preBack j) F.factors
lemma back_base (x : X) : F.back (F.base x) = x :=
  lift_apply F.quotientU (preBack j) F.factors (.inl x)
end
section
open CapHomology.RealHandle.Adjunction (Middle contractMiddle)
abbrev CutAnnulus := (S1 × puncture point) × Middle
def qM : C(CutAnnulus,↥(F.U ∩ F.V)) := by
  refine ⟨fun z => ⟨(F.away ((F.solid_off z.1.1 z.1.2 z.2).mpr z.2.property.1)).val,
    (F.solid_off z.1.1 z.1.2 z.2).mpr z.2.property.1,
    (F.solid_inner z.1.1 z.1.2 z.2).mpr ⟨z.2.property.2,z.1.2.property⟩⟩,?_⟩
  exact ((F.solid.continuous.comp
    ((continuous_fst.fst.prodMk continuous_fst.snd.subtypeVal).prodMk
      continuous_snd.subtypeVal)).subtype_mk _).subtype_mk _
lemma quotientM [CompactSpace X] : IsQuotientMap F.qM := by
  refine partQuot F.quotGlue (intoLens (F.U ∩ F.V))
    (intoLens_inj (F.U ∩ F.V)) F.qM.continuous
    (Sum.inr ∘ Prod.map (Prod.map id Subtype.val) Subtype.val)
    (isOpenMap_inr.comp ((IsOpenMap.id.prodMap
      isClosed_singleton.isOpen_compl.isOpenMap_subtypeVal).prodMap
      isOpen_Ioo.isOpenMap_subtypeVal)) (fun _ => rfl) ?_
  rintro (x|⟨⟨s,t⟩,r⟩) y he
  · exact (y.property.2.1 ⟨x,he⟩).elim
  · change F.solid ((s,t),r) = y.val.val at he
    have hu : y.val.val ∉ Set.range F.core := y.property.1
    have hv : y.val.val ∈ ((Set.range F.i)ᶜ ∩ (Set.range F.slice)ᶜ) := y.property.2
    rw [← he,F.solid_off] at hu
    rw [← he,F.solid_inner] at hv
    exact ⟨((s,⟨t,hv.2⟩),⟨r,hu,hv.1⟩),rfl⟩
lemma injM : Injective F.qM := by
  rintro ⟨⟨s,t⟩,r⟩ ⟨⟨a,b⟩,u⟩ h
  obtain ⟨⟨hr,hs⟩,ht⟩ := (F.solid_eq s t a b r u).mp
    (congrArg (intoLens (F.U ∩ F.V)) h)
  exact Prod.ext (Prod.ext (hs.resolve_left (ne_of_gt r.property.1)) (Subtype.ext ht))
    (Subtype.ext hr)
variable [CompactSpace X]
def annulus : CutAnnulus ≃ₜ ↥(F.U ∩ F.V) :=
  (Equiv.ofBijective F.qM ⟨F.injM,F.quotientM.surjective⟩).toHomeomorphOfContinuousOpen
    F.qM.continuous (F.quotientM.isCoinducing.isOpenMap_of_injective F.injM)
def overlapEquiv : ↥(F.U ∩ F.V) ≃ₕ S1 := by
  letI : Fact (finrank ℝ (CapHomology.SphereCuts.R 2) = 1 + 1) :=
    ⟨by simp [CapHomology.SphereCuts.R]⟩
  letI := (CapHomology.SphereCuts.chart 1 point).contractibleSpace
  letI := contractMiddle
  exact (F.annulus.symm.toHomotopyEquiv.trans forget).trans forget
end
end
section
open ModHom Exterior.Singular
open CapHomology.RealHandle (point)
lemma filled_zero :
    homologyMap (singular.map (ofHom j)) 2 ≫
      homologyMap (singular.map (ofHom F.i)) 2 = 0 := by
  have h : TopCat.Homotopy (ofHom j ≫ ofHom F.i)
      (ofHom longitudeProj ≫ ofHom F.core) := F.seamHtpy.symm
  rw [← homologyMap_comp,← singular.map_comp]
  refine (TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor h Q 2).trans ?_
  change homologyMap (singular.map (ofHom longitudeProj ≫ ofHom F.core)) 2 = 0
  rw [singular.map_comp,homologyMap_comp]
  have e : homologyMap (singular.map (ofHom F.core)) 2 = 0 := circleZero.eq_of_src _ _
  rw [e,comp_zero]
lemma marked_of_mono (hi : Mono (homologyMap (singular.map (ofHom F.i)) 2))
    (r : Path CapHomology.RealHandle.point CapHomology.RealHandle.point) : Chiral.Filled (Dual.torus j r) := by
  apply marked_zero _ r
  rw [← cancel_mono (homologyMap (singular.map (ofHom F.i)) 2), F.filled_zero,
    zero_comp]
variable [CompactSpace X]
lemma base_mono : Mono (homologyMap (singular.map (ofHom F.base)) 2) := by
  have h : F.back.comp F.base = idMap X :=
    map_ext (fun x => F.back_base x)
  have hi : (F.back.comp F.base).Homotopic (idMap X) := by rw [h]
  have m : Mono (homologyMap (singular.map (ofHom F.base)) 2 ≫
      homologyMap (singular.map (ofHom F.back)) 2) := by
    rw [homol_comp Q _ _ hi]
    infer_instance
  exact mono_of_mono _ (homologyMap (singular.map (ofHom F.back)) 2)
lemma exterior_mono (hp : Mono (homologyMap (singular.map (Cuts.into F.p)) 2))
    (hm : Mono (homologyMap (OpenCover.comparison F.U F.V) 2)) :
    Mono (homologyMap (singular.map (ofHom F.i)) 2) := by
  have hu := Puncture.into_mono F.U F.V hm (circleZero.of_iso (homologyIso F.overlapEquiv 2))
  have hb := F.base_mono
  have e : ofHom F.i = ofHom F.base ≫ OpenCover.into F.U ≫ Cuts.into F.p := rfl
  rw [e,singular.map_comp,singular.map_comp,homologyMap_comp,homologyMap_comp]
  infer_instance
end
end Dual.Filling
namespace ModHom
open LensTower Heegaard
lemma punctured_mono (p : L9) :
    Mono (homologyMap (singular.map (Cuts.into p)) 2) :=
  Heegaard.mono (OpenCover.mono _ _ (solid_open 0) (solid_open 1) union_solid) p
end ModHom
namespace Dual.Filling
open ModHom Exterior.Singular
open CapHomology.RealHandle (point)
variable {X : Type} [TopologicalSpace X] [CompactSpace X] {D : Polar}
    {j : C(S1 × S1,X)} (F : Filling D j)
lemma incl_mono :
    Mono (homologyMap (singular.map (ofHom F.i)) 2) :=
  F.exterior_mono (punctured_mono F.p) (OpenCover.mono _ _ F.openU F.openV F.union)
include F in
lemma marked_zero (r : Path CapHomology.RealHandle.point CapHomology.RealHandle.point) : Chiral.Filled (Dual.torus j r) :=
  F.marked_of_mono F.incl_mono r
end Dual.Filling
namespace Chiral
section
open CapHomology.RealHandle LensTower.Cyclic
lemma character (R : SmoothData) : R.surgery.trace.HasCharacter := by
  obtain ⟨r,hr⟩ := Path.Homotopic.Quotient.mk_surjective Dual.angularTurn.toPath
  exact from_product R.surgery ⟨r,hr,stokes _ (R.surgery.F.marked_zero r)⟩
end
section
open Calibration LensTower.Cyclic
lemma order_three (hm : (ChiralBand.ConvertibleBySingleSmoothing (ChiralBand.torusKnot 9) (ChiralBand.torusKnot (-9)))) :
    ∃ R : SmoothData, R.surgery.trace.HasCharacter := by
  obtain ⟨R⟩ := smoothData hm
  exact ⟨R,character R⟩
end
end Chiral
namespace Chiral.Cap
section
open CapHomology CapHomology.RealHandle LensTower LensTower.Cyclic GlueCover
def lens : C(L3,L9) := ⟨LensTower.project,quotProject.continuous⟩
variable (T : TwoEnded) {b : T.W} (χ : FundamentalGroup T.W b →* Deck)
def drop : C(Total χ,T.W) := ⟨pr χ,cont_pr χ⟩
def bottom (i : Fin 2) : C(L9,T.W) := (T.A (decide (i = 1))).incoming
lemma liftEnd (hs : Surjective χ) (i : Fin 2) :
    ∃ a : C(L3,Total χ), Cartesian a (bottom T i) lens (drop T χ) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty L9)
  obtain ⟨e,he⟩ := Cyclic.lensRestr χ (HandleChart.charts (T.A false)) hs
    (bottom T i) x ((T.A (decide (i = 1))).endOnto x)
  let a : C(L3,Total χ) := ⟨fun z => (e z).val.2,
    continuous_snd.comp (continuous_subtypeVal.comp e.continuous)⟩
  have fst (z : L3) : (e z).val.1 = lens z := congrFun he z
  refine ⟨a,fun z => ?_,fun v w eq => ?_⟩
  · exact (congrArg (bottom T i) (fst z)).symm.trans (e z).prop
  · let y : Pull (bottom T i) (pr χ) := ⟨(v,w),eq⟩
    refine ⟨e.symm y,⟨?_,?_⟩,?_⟩
    · rw [← fst,e.apply_symm_apply]
    · change (e (e.symm y)).val.2 = _
      rw [e.apply_symm_apply]
    · rintro z ⟨hz,ha⟩
      exact e.injective (by
        rw [e.apply_symm_apply]
        exact Subtype.ext (Prod.ext ((fst z).trans hz) ha))
lemma topCompact [CompactSpace T.W] : CompactSpace (Total χ) :=
  Filling.cptFiniteCover (HandleChart.cyclicCover (T.A false) χ)
    (fun y => Set.finite_coe_iff.mp (Nat.finite_of_card_ne_zero (by rw [Cyclic.degree]; decide)))
lemma topHaus [T2Space T.W] : T2Space (Total χ) := by
  exact LensTower.coverHausdorff (HandleChart.cyclicCover (T.A false) χ)
lemma traceCompact (R : SmoothData) : CompactSpace R.surgery.trace.W :=
  Ordinary.compact R.surgery.F.a
lemma traceHaus (R : SmoothData) : T2Space R.surgery.trace.W := R.surgery.haus
end
section
open LensTower FreePlug GlueCover
def lowRim : C(L9,Lower) := by
  let f : L9 → Lower := Quotient.lift (fun x => FreePlug.π (rim (q3 x))) (by
    intro x y h
    obtain ⟨g,rfl⟩ := (show ∃ g : G, g • y = x from h)
    exact FreePlug.orbit g (q3 y))
  exact ⟨f,covering9.toIsQuotientMap.continuous_iff.mpr
    (FreePlug.π.continuous.comp (rim.continuous.comp covering3.toIsQuotientMap.continuous))⟩
lemma capComm (x : L3) : lowRim (lens x) = FreePlug.π (rim x) := by
  obtain ⟨z,rfl⟩ := covering3.toIsQuotientMap.surjective x
  rfl
lemma capSquare : Cartesian rim lowRim lens FreePlug.π where
  comm := capComm
  fiber x y e := by
    let f : (lens ⁻¹' {x}) → (FreePlug.π ⁻¹' {lowRim x}) :=
      fun z => ⟨rim z.val,(capComm z.val).symm.trans (congrArg lowRim z.prop)⟩
    have hx : card (lens ⁻¹' {x}) = 3 := degree3 x
    have hy := FreePlug.degree (lowRim x)
    have := Nat.finite_of_card_ne_zero (show card (lens ⁻¹' {x}) ≠ 0 by rw [hx]; decide)
    have := Nat.finite_of_card_ne_zero
      (show card (FreePlug.π ⁻¹' {lowRim x}) ≠ 0 by rw [hy]; decide)
    have bij := (Nat.bijective_iff_injective_and_card f).mpr
      ⟨fun _ _ h => Subtype.ext (rim_inj (congrArg Subtype.val h)),hx.trans hy.symm⟩
    obtain ⟨a,h⟩ := bij.surjective ⟨y,e.symm⟩
    have ha := congrArg Subtype.val h
    exact ⟨a.val,⟨a.prop,ha⟩,fun _ hz => rim_inj (hz.2.trans ha.symm)⟩
end
section
open LensTower LensTower.Cyclic FreePlug GlueCover DoubleCyl
variable (R : SmoothData) {b : R.surgery.trace.W}
  (χ : FundamentalGroup R.surgery.trace.W b →* Deck) (hs : Surjective χ)
def ends (i : Fin 2) : C(L3,Total χ) := (liftEnd R.surgery.trace χ hs i).choose
lemma squares : Cartesian (both (ends R χ hs)) (both (bottom R.surgery.trace))
    (two lens) (drop R.surgery.trace χ) :=
  bothCartesian (fun i => (liftEnd R.surgery.trace χ hs i).choose_spec)
abbrev Base := D (both (bottom R.surgery.trace)) (two lowRim)
abbrev Top := D (both (ends R χ hs)) (two rim)
def projection : C(Top R χ hs,Base R) :=
  GlueCover.project (squares R χ hs) capSquare.two
lemma lowerHaus : T2Space Lower := by infer_instance
local instance lowerHaus_loc62 : type_of% @lowerHaus := @lowerHaus
lemma baseCompact : CompactSpace (Base R) := by
  have := traceCompact R
  infer_instance
lemma baseHaus : T2Space (Base R) := by
  have := traceHaus R
  infer_instance
lemma totalCompact : CompactSpace (Top R χ hs) := by
  have := traceCompact R
  have := topCompact R.surgery.trace χ
  infer_instance
lemma totalHaus : T2Space (Top R χ hs) := by
  have := traceHaus R
  have := topHaus R.surgery.trace χ
  infer_instance
lemma covering : IsCoveringMap (projection R χ hs) := by
  have := traceCompact R
  have := traceHaus R
  have := topCompact R.surgery.trace χ
  have := topHaus R.surgery.trace χ
  exact GlueCover.cover (squares R χ hs) capSquare.two
    (HandleChart.cyclicCover (R.surgery.trace.A false) χ) (twoCover FreePlug.covering)
lemma degree (x : Base R) : card (projection R χ hs ⁻¹' {x}) = 3 :=
  GlueCover.degree (squares R χ hs) capSquare.two (Cyclic.degree χ)
    (twoDegree (q := FreePlug.π) FreePlug.degree) x
end
end Chiral.Cap
namespace FreePlug.Van
open DoubleCyl Chiral.Pinch
variable {L L' A A' : Type} [TopologicalSpace L] [TopologicalSpace L']
  [TopologicalSpace A] [TopologicalSpace A'] {g : C(L,A)} {g' : C(L',A')}
  {q : C(L',L)} {r : C(A',A)} (k : g.comp q = r.comp g')
def inducedCone : C(Cone g',Cone g) :=
  desc (pt L') g' (constMap _ (vertex g))
    ⟨right (pt L) g ∘ r,(right_cont _ _).comp r.continuous⟩
    ⟨fun z => mid (pt L) g (q z.1,z.2),
      (mid_cont _ _).comp ((q.continuous.comp continuous_fst).prodMk continuous_snd)⟩
    (by intro l; rw [coe_mk,mid_zero]; rfl)
    (by intro l; have h : g (q l) = r (g' l) := congr_fun k l; simp [h])
@[simp] lemma inducedCone_mid (l : L') (t : I) :
    inducedCone k (mid (pt L') g' (l,t)) = mid (pt L) g (q l,t) := desc_mid _ _ _ _ _ _ _ _
end FreePlug.Van
namespace Chiral.Cap
open LensTower LensTower.Cyclic FreePlug GlueCover Pinch
variable (R : SmoothData) {b : R.surgery.trace.W}
  (χ : FundamentalGroup R.surgery.trace.W b →* Deck) (hs : Surjective χ)
abbrev basePinch (i : Fin 2) : C(Base R,Cone lowRim) :=
  pinch (both (bottom R.surgery.trace)) lowRim i
lemma rim_comm : lowRim.comp lens = FreePlug.π.comp rim :=
  map_ext capSquare.comm
def coneProjection : C(Cone rim,Cone lowRim) := FreePlug.Van.inducedCone rim_comm
end Chiral.Cap
namespace Chiral.Relative
open AlgebraicTopology CapHomology AW
variable {B Y Z : Type} [TopologicalSpace B] [TopologicalSpace Y] [TopologicalSpace Z]
lemma constant_zero (B : Type) [TopologicalSpace B] (p : Y) (n : ℕ) (hn : n ≠ 0) :
    homologyMap (inc (constMap B p)) n = 0 := by
  let a := ofHom (constMap B ())
  let b := ofHom (constMap Unit p)
  have h : homologyMap (singular.map a) n = 0 :=
    (contractibleHomol Q Unit n hn).eq_of_tgt _ _
  change homologyMap (singular.map (a ≫ b)) n = _
  rw [singular.map_comp,homologyMap_comp,h,zero_comp]
lemma push_const_zero (B : Type) [TopologicalSpace B] (p : Y) :
    pushAt 2 (constMap B p) = 0 := by
  rw [pushAt,constant_zero _ _ 2 (by decide)]
  rfl
lemma exists_normalized (φ : Module.Dual ℚ (H2 Y)) (p : Y) :
    ∃ a, Rep a φ ∧ ∀ (B : Type) [TopologicalSpace B],
      (inc (constMap B p)).f 2 ≫ a = 0 := by
  let c := constMap Y p
  obtain ⟨a,ha⟩ := exists_rep φ
  refine ⟨a - (inc c).f 2 ≫ a,?_,?_⟩
  · have hr : Rep ((inc c).f 2 ≫ a) ((pushAt 2 c).dualMap φ) := ha.pull c
    rw [show pushAt 2 c = 0 from push_const_zero _ _] at hr
    intro z
    change a _ - ((inc c).f 2 ≫ a) _ = _
    rw [ha z,hr z]
    simp
  · intro B _
    have h : (inc (constMap B p)).f 2 ≫ (inc c).f 2 =
        (inc (constMap B p)).f 2 := by
      unfold inc
      rw [← comp_f,← singular.map_comp]
      rfl
    rw [comp_sub,← assoc,h,sub_self]
lemma norm_on (f : C(B,Y)) (p : Y) (U : Set B)
    (hf : ∀ x ∈ U, f x = p) {a : (chainOf Y).X 2 ⟶ Q}
    (h : ∀ (X : Type) [TopologicalSpace X], (inc (constMap X p)).f 2 ≫ a = 0) :
    (singular.map (OpenCover.into U)).f 2 ≫ (inc f).f 2 ≫ a = 0 := by
  have he : OpenCover.into U ≫ ofHom f = ofHom (constMap ↥U p) := by
    ext x
    exact hf x x.prop
  unfold inc
  rw [← assoc,← comp_f,← singular.map_comp,he]
  exact h _
lemma cap4_zero (Y : TopCat.{0}) : cap4 (Y := Y) 0 = 0 := by
  simpa using cap4_smul (Y := Y) 0 (0 : (chains Y).X 2 ⟶ Q)
lemma capMap_mixed (t : Q ⟶ (chainOf B).X 4)
    (ht : t ≫ (chainOf B).d 4 3 = 0)
    (f : C(B,Y)) (g : C(B,Z)) (p : Y) (q : Z) (U V : Set B)
    (hf : ∀ x ∈ U, f x = p) (hg : ∀ x ∈ V, g x = q)
    (u : Q ⟶ (chainOf ↥U).X 4) (v : Q ⟶ (chainOf ↥V).X 4)
    (h : t = u ≫ (singular.map (OpenCover.into U)).f 4 +
      v ≫ (singular.map (OpenCover.into V)).f 4)
    (φ : Module.Dual ℚ (H2 Y)) (ψ : Module.Dual ℚ (H2 Z)) :
    (pushAt 2 g).dualMap ψ
      (capMap t ht ((pushAt 2 f).dualMap φ)) = 0 := by
  obtain ⟨a,ha,za⟩ := exists_normalized φ p
  obtain ⟨b,hb,zb⟩ := exists_normalized ψ q
  have hu := norm_on f p U hf za
  have hv := norm_on g q V hg zb
  rw [capMap_eval t ht (ha.pull f) (hb.pull g),h,add_comp,
    assoc u,assoc v,cap4_natural,cap4_natural,hu,cap4_zero,
    zero_comp,comp_zero,zero_add,assoc v,assoc,hv,
    comp_zero,comp_zero]
  rfl
end Chiral.Relative
namespace Chiral.Pinch
open CapHomology
open Chiral.Calibration DoubleCyl
section
section
variable {A B C : Chain} (i : A ⟶ B) (j : A ⟶ C) [Mono i]
lemma joint_zero (hA : IsZero (A.homology 2))
    (b : B.homology 2) (c : C.homology 2)
    (h : homologyMap (pushout.inl i j) 2 b + homologyMap (pushout.inr i j) 2 c = 0) :
    b = 0 ∧ c = 0 := by
  have hm : Mono (homologyMap (biprod.desc (pushout.inl i j) (pushout.inr i j)) 2) :=
    ((glueExact i j).homology_exact₂ 2).mono_g (hA.eq_of_src _ _)
  let a := (biprod.inl : B ⟶ B ⊞ C)
  let d := (biprod.inr : C ⟶ B ⊞ C)
  have he : homologyMap a 2 b + homologyMap d 2 c = 0 := by
    apply (ModuleCat.mono_iff_injective _).mp hm
    rw [map_add,map_zero]
    change (homologyMap a 2 ≫ homologyMap _ 2) b + (homologyMap d 2 ≫ homologyMap _ 2) c = 0
    rw [← homologyMap_comp,← homologyMap_comp]
    simpa only [a,d,biprod.inl_desc,biprod.inr_desc] using h
  constructor
  · have e := congrArg (homologyMap (biprod.fst : B ⊞ C ⟶ B) 2).hom he
    rw [map_add,map_zero] at e
    change (homologyMap a 2 ≫ homologyMap biprod.fst 2) b +
      (homologyMap d 2 ≫ homologyMap biprod.fst 2) c = 0 at e
    rw [← homologyMap_comp,← homologyMap_comp] at e
    unfold a d at e
    rw [biprod.inl_fst,biprod.inr_fst,homologyMap_id,homologyMap_zero] at e
    change b + 0 = 0 at e
    rwa [add_zero] at e
  · have e := congrArg (homologyMap (biprod.snd : B ⊞ C ⟶ C) 2).hom he
    rw [map_add,map_zero] at e
    change (homologyMap a 2 ≫ homologyMap biprod.snd 2) b +
      (homologyMap d 2 ≫ homologyMap biprod.snd 2) c = 0 at e
    rw [← homologyMap_comp,← homologyMap_comp] at e
    unfold a d at e
    rw [biprod.inl_snd,biprod.inr_snd,homologyMap_id,homologyMap_zero] at e
    change 0 + c = 0 at e
    rwa [zero_add] at e
end
variable {X : Type} [TopologicalSpace X] (P T : Set X)
lemma raw_inj (h : Mono (homologyMap (OpenCover.comparison P T) 2))
    (hz : IsZero (H2 ↥(P ∩ T))) : Injective (CapCover.raw P T) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨b,c⟩ e
  have hz' : b = 0 ∧ c = 0 := by
    apply joint_zero (singular.map (OpenCover.left P T)) (singular.map (OpenCover.right P T)) hz
    apply (ModuleCat.mono_iff_injective _).mp h
    rw [map_add,map_zero]
    change (homologyMap (pushout.inl _ _) 2 ≫ homologyMap (OpenCover.comparison P T) 2) b +
      (homologyMap (pushout.inr _ _) 2 ≫ homologyMap (OpenCover.comparison P T) 2) c = 0
    rw [← homologyMap_comp,← homologyMap_comp,OpenCover.comparison,pushout.inl_desc,pushout.inr_desc]
    exact e
  exact Prod.ext hz'.1 hz'.2
end
section
variable {L W A : Type} [TopologicalSpace L] [TopologicalSpace W] [TopologicalSpace A]
  (f : C(L,W)) (g : C(L,A))
def joint : H2 W × H2 A →ₗ[ℚ] H2 (D f g) :=
  (pushAt 2 (leftIn f g)).coprod (pushAt 2 (rightIn f g))
lemma joint_bij (h : EndVanishing (chainOf L)) :
    Bijective (joint f g) := by
  constructor
  · have hm := raw_inj (U f g) (V f g)
      (OpenCover.mono_all _ _ 2 (openU f g) (openV f g) (union f g))
      (h.h₂.of_iso (homologyIso (overlap f g) 2))
    let e := (homologyIso (eU f g) 2).toLinearEquiv.symm.prodCongr
      (homologyIso (eV f g) 2).toLinearEquiv.symm
    have he : joint f g = (CapCover.raw (U f g) (V f g)).comp e.toLinearMap := by
      apply LinearMap.ext
      rintro ⟨x,y⟩
      change _ = pushAt 2 (inclusion (U f g)) (pushAt 2 (sectionU f g) x) +
        pushAt 2 (inclusion (V f g)) (pushAt 2 (sectionV f g) y)
      rw [pushAt_comp,pushAt_comp]
      rfl
    rw [he]
    exact hm.comp e.injective
  · intro x
    obtain ⟨w,a,ha⟩ := split_images f g h.h₁ x
    exact ⟨(w,a),ha⟩
abbrev includeCap := rightIn (pt L) g
lemma includeCap_bij (h : EndVanishing (chainOf L)) :
    Bijective (pushAt 2 (includeCap g)) := by
  have hj := joint_bij (pt L) g h
  have hz : pushAt 2 (leftIn (pt L) g) = 0 := Relative.push_const_zero Unit (vertex g)
  have e (x : H2 Unit) (y : H2 A) :
      joint (pt L) g (x,y) = pushAt 2 (includeCap g) y := by
    rw [joint,LinearMap.coprod_apply,hz,LinearMap.zero_apply,zero_add]
  constructor
  · intro a b hab
    have h' := hj.injective (show joint (pt L) g (0,a) = joint (pt L) g (0,b) by
      rw [e,e,hab])
    exact (Prod.mk.inj h').2
  · intro x
    obtain ⟨⟨s,y⟩,hy⟩ := hj.surjective x
    exact ⟨y,(e s y).symm.trans hy⟩
def includeCapIso (h : EndVanishing (chainOf L)) :
    H2 A ≃ₗ[ℚ] H2 (Cone g) :=
  LinearEquiv.ofBijective _ (includeCap_bij g h)
end
end Chiral.Pinch
namespace Chiral.Cap
open CapHomology FreePlug LensTower DoubleCyl Pinch Relative
def coneIso : H2 (Cone rim) ≃ₗ[ℚ] H2 (Cone lowRim) :=
  (includeCapIso rim Mesh.lens_three).symm.trans
    (upperLower.trans (includeCapIso lowRim Mesh.lens_nine))
lemma coneIso_apply (x : H2 (Cone rim)) :
    coneIso x = pushAt 2 coneProjection x := by
  obtain ⟨y,rfl⟩ := (includeCapIso rim Mesh.lens_three).surjective x
  unfold coneIso
  rw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,LinearEquiv.trans_apply]
  change pushAt 2 (includeCap lowRim) (pushAt 2 FreePlug.π y) =
    pushAt 2 coneProjection (pushAt 2 (includeCap rim) y)
  rw [pushAt_comp,pushAt_comp]
  rfl
end Chiral.Cap
namespace Chiral.Orient
section
open CapHomology Pinch Relative DoubleCyl GlueCover
section
abbrev Cn (X : Type) [TopologicalSpace X] (n : ℕ) := Q ⟶ (chainOf X).X n
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {n : ℕ}
def send (f : C(X,Y)) (x : Cn X n) : Cn Y n := x ≫ (inc f).f n
def bd (x : Cn X (n+1)) : Cn X n := x ≫ (chainOf X).d (n+1) n
lemma send_comp (f : C(X,Y)) (g : C(Y,Z)) (x : Cn X n) :
    send g (send f x) = send (g.comp f) x := by
  unfold send inc
  rw [assoc,← comp_f,← singular.map_comp]
  rfl
lemma bd_send (f : C(X,Y)) (x : Cn X (n+1)) :
    bd (send f x) = send f (bd x) := by
  unfold bd send
  rw [assoc,(inc f).comm,← assoc]
lemma send_add (f : C(X,Y)) (x y : Cn X n) :
    send f (x + y) = send f x + send f y := by
  unfold send
  rw [add_comp]
lemma send_sub (f : C(X,Y)) (x y : Cn X n) :
    send f (x - y) = send f x - send f y := sub_comp _ _ _
lemma bd_add (x y : Cn X (n+1)) :
    bd (x + y) = bd x + bd y := by
  unfold bd
  rw [add_comp]
lemma bd_sub (x y : Cn X (n+1)) :
    bd (x - y) = bd x - bd y := sub_comp _ _ _
def slice (X : Type) [TopologicalSpace X] (t : I) : C(X,X × I) :=
  ⟨fun x => (x,t),continuous_id.prodMk continuous_const⟩
def sweep (X : Type) [TopologicalSpace X] :
    TopCat.Homotopy (ofHom (slice X 0)) (ofHom (slice X 1)) where
  toFun z := (z.2,z.1)
  map_zero_left _ := rfl
  map_one_left _ := rfl
def collar (z : Cn X 3) : Cn (X × I) 4 :=
  z ≫ ((sweep X).singularChainComplexFunctorObjMap Q).hom 3 4
lemma bd_collar (z : Cn X 3) (hz : bd z = 0) :
    bd (collar z) = send (slice X 0) z - send (slice X 1) z := by
  let H := (sweep X).singularChainComplexFunctorObjMap Q
  have e := H.comm 3
  rw [Homotopy.dNext_succ_chainComplex,Homotopy.prevD_chainComplex] at e
  unfold bd at hz
  unfold send inc collar bd
  rw [e,comp_add,comp_add,← assoc,hz,
    zero_comp,zero_add,add_sub_cancel_right,assoc]
end
section
abbrev H3 (X : Type) [TopologicalSpace X] := homologyOf X 3
variable {L W : Type} [TopologicalSpace L] [TopologicalSpace W]
def seamClass (z : Cn L 3) (hz : bd z = 0) : Q ⟶ H3 L :=
  (chainOf L).liftCycles z 2 (next_nat_succ 2) hz ≫
    (chainOf L).homologyπ 3
lemma seam_eq (z : Cn L 3) (hz : bd z = 0) :
    seamClass z hz = z ≫ classExt L 3 := (classExt_cycle 2 z hz).symm
lemma seam_map (g : C(L,W)) (z : Cn L 3) (hz : bd z = 0) :
    send g z ≫ classExt W 3 = seamClass z hz ≫ homologyMap (inc g) 3 := by
  have h : bd (send g z) = 0 := by rw [bd_send,hz]; simp [send]
  rw [← seam_eq _ h]
  unfold seamClass send
  rw [assoc,homologyπ_naturality,← assoc]
  erw [liftCycles_comp_cyclesMap]
lemma bounds_iff (u : Cn W 3) (hu : bd u = 0) :
    (∃ w : Cn W 4, bd w = u) ↔ seamClass u hu = 0 := by
  let K := chainOf W
  let l := K.liftCycles u 2 (next_nat_succ 2) hu
  constructor
  · rintro ⟨w,hw⟩
    have h : l = w ≫ K.toCycles 4 3 := by
      unfold l
      erw [← cancel_mono (K.iCycles 3),liftCycles_i,assoc,toCycles_i]
      exact hw.symm
    change l ≫ K.homologyπ 3 = 0
    rw [h,assoc,toCycles_comp_homologyπ,comp_zero]
  · intro h
    obtain ⟨A,π,hπ,w,hw⟩ :=
      (K.comp_homologyπ_eq_zero_iff_up_to_refinements 4 3 (ChainComplex.prev ℕ 3) l).mp h
    refine ⟨Projective.factorThru (𝟙 Q) π ≫ w,?_⟩
    change (_ ≫ w) ≫ K.d 4 3 = u
    rw [assoc,← toCycles_i,← assoc w,← hw,← assoc,
      ← assoc,Projective.factorThru_comp,Category.id_comp]
    exact liftCycles_i _ _ _ _ _
variable (f : Fin 2 → C(L,W)) (z : Cn L 3) (hz : bd z = 0)
def endSum := send (f 0) z + send (f 1) z
include hz in
lemma endSum_cycle : bd (endSum f z) = 0 := by
  rw [endSum,bd_add,bd_send,bd_send,hz]
  simp [send]
def Opposite : Prop :=
  seamClass z hz ≫ homologyMap (inc (f 0)) 3 =
    -(seamClass z hz ≫ homologyMap (inc (f 1)) 3)
lemma trace_chain_iff : (∃ w : Cn W 4, bd w = endSum f z) ↔ Opposite f z hz := by
  rw [bounds_iff _ (endSum_cycle f z hz),seam_eq,endSum,add_comp,
    seam_map _ z hz,seam_map _ z hz,Opposite,add_eq_zero_iff_eq_neg]
lemma push4_const (p : W) (u : H4 L) : push4 (constMap L p) u = 0 := by
  rw [push4,constant_zero _ _ 4 (by decide)]
  rfl
end
end
section
open CapHomology
open CapHomology.Cuts CapHomology.SphereCuts
open CapHomology.Mesh (punctureShift)
lemma circle_high (n : ℕ) (hn : n ≠ 0) :
    IsZero (homologyOf S1 (n+1)) := by
  let a := Mesh.circlePole
  have : Fact (finrank ℝ (R 2) = 1 + 1) := ⟨by simp [R]⟩
  have : Finite ZeroSphere := Nat.finite_of_card_ne_zero (by rw [card_two]; decide)
  have : TotallyDisconnectedSpace (TopCat.of ZeroSphere) :=
    inferInstanceAs (TotallyDisconnectedSpace ZeroSphere)
  have z := AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    V n Q (TopCat.of ZeroSphere) hn
  let e := (overlapChart 1 a).toHomotopyEquiv.trans punctureToZeroSphere
  exact z.of_iso (punctureShift 1 a n hn ≪≫ homologyIso e n)
end
section
open CapHomology LensTower
open CapHomology.SphereCuts
lemma sphere_shift (n : ℕ) (hn : n ≠ 0) :
    Nonempty (homologyOf S3 (n+2) ≅ homologyOf S1 n) := by
  let b := Mesh.twoPole
  let c := Mesh.threePole
  have : Fact (finrank ℝ LensTower.V = 3 + 1) := ⟨dimV⟩
  have : Fact (finrank ℝ (R 3) = 2 + 1) := ⟨by simp [R]⟩
  exact ⟨Mesh.punctureShift 3 c (n+1) (by omega) ≪≫ homologyIso (overlapEquiv 3 c) (n+1) ≪≫
    Mesh.punctureShift 2 b n hn ≪≫ homologyIso (overlapEquiv 2 b) n⟩
lemma sphere_four : IsZero (homologyOf S3 4) :=
  (circle_high 1 one_ne_zero).of_iso (sphere_shift 2 (by decide)).some
lemma sphere_three : AtMost (homologyOf S3 3) 1 := by
  exact Mesh.circleBound.transport (sphere_shift 1 one_ne_zero).some
lemma lens_bound {X G : Type} [TopologicalSpace X] [Group G] [MulAction G S3] [Finite G]
    {p : S3 → X} (hp : IsQuotientCoveringMap p G) : AtMost (H3 X) 1 := by
  have := FreePlug.transfer_epi hp 3
  exact sphere_three.quotient (homologyMap (singular.map (CapHomology.quotientMap hp)) 3)
lemma lens_three : AtMost (homologyOf L3 3) 1 := lens_bound covering3
end
end Chiral.Orient
namespace FreePlug.A2
open CapHomology Chiral.Orient
lemma shell_four : IsZero (homologyOf Shell 4) :=
  (shell_bound (affineEstimate (AtMost.ofZero sphere_four)
    (AtMost.ofZero (circle_high 2 (by decide))))).zero
abbrev sphereDim := finrank ℚ (homologyOf LensTower.S3 3)
lemma affine_three : rankAt X 3 (sphereDim + sphereDim + sphereDim) :=
  affineEstimate ⟨sphere_three.finite,le_rfl⟩ (AtMost.ofZero (circle_high 1 one_ne_zero))
end FreePlug.A2
namespace FreePlug.Detect
open LensTower
abbrev c (p : Shell) := cutoff p.val.2.1
abbrev u (p : Shell) := p.val.1.val 0
abbrev v (p : Shell) := p.val.1.val 1
abbrev z (p : Shell) := p.val.2.2
def first (p : Shell) := u p - (c p : ℂ) * conj (v p)
def weight (p : Shell) := 1 - c p + c p ^ 2 * ‖v p‖ ^ 2
def chosen (r : H) (p : Shell) := root r * A2.cbrt (weight p)
def detector (r : H) (p : Shell) :=
  v p * (z p ^ 2 + chosen r p * z p + chosen r p ^ 2) * root r / 3 + (z p - chosen r p)
lemma weight_eq (p : Shell) (e : first p = 0) : z p ^ 3 = (weight p : ℂ) := by
  have h : z p ^ 3 = 1 - (c p : ℂ) + c p * (u p * v p) := p.prop
  rw [sub_eq_zero.mp e] at h
  rw [h,weight,ofReal_add,ofReal_sub,ofReal_one,
    ofReal_mul,ofReal_pow,← normSq_eq_norm_sq,← mul_conj]
  ring
lemma second_ne (p : Shell) (e : first p = 0) : v p ≠ 0 := by
  intro h
  have k : u p = 0 := by simpa only [first,h,map_zero,mul_zero,sub_zero] using e
  have eq : ‖u p‖ ^ 2 + ‖v p‖ ^ 2 = 1 := (Puncture.sphere_iff _).mp p.val.1.prop
  simp [k,h] at eq
lemma weight_pos (p : Shell) (e : first p = 0) : 0 < weight p := by
  have h : c p ≤ 1 := (cutoff_bounds _).2
  rcases h.eq_or_lt with h|h
  · have := second_ne p e
    rw [weight,h]
    simp [this]
  exact add_pos_of_pos_of_nonneg (sub_pos.mpr h) (by positivity)
lemma detector_ne (r : H) (p : Shell) (e : first p = 0) : detector r p ≠ 0 := by
  have h := weight_pos p e
  have rt := Units.ne_zero r.val.val
  have b : chosen r p ≠ 0 := mul_ne_zero rt (A2.cbrt_ne h)
  unfold detector
  by_cases a : z p = chosen r p
  · rw [a,sub_self,add_zero,show chosen r p ^ 2 + chosen r p * chosen r p +
        chosen r p ^ 2 = 3 * chosen r p ^ 2 by ring]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (second_ne p e)
      (mul_ne_zero (by norm_num) (pow_ne_zero _ b))) rt) (by norm_num)
  have hx : chosen r p ^ 3 = z p ^ 3 := by
    rw [chosen,mul_pow,root_cube,one_mul,A2.cbrt_pow h.le,weight_eq p e]
  have eq : (z p - chosen r p) *
      (z p ^ 2 + chosen r p * z p + chosen r p ^ 2) = 0 := by linear_combination -hx
  rw [(mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr a),mul_zero,zero_mul,zero_div,zero_add]
  exact sub_ne_zero.mpr a
def read (r : H) : C(Shell,A2.P) :=
  ⟨fun p => ⟨!₂[first p,detector r p],by
    intro e
    exact detector_ne r p (congrArg (fun w : V => w 0) e) (congrArg (fun w : V => w 1) e)⟩,by
    apply subtype_mk
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous first
      unfold first c u v
      (have := FreePlug.cutoff_cont; fun_prop)
    · change Continuous (detector r)
      unfold detector chosen weight c z v
      (have := FreePlug.cutoff_cont; have := FreePlug.A2.cbrt_cont; fun_prop)⟩
def unitIn : C(S3,A2.P) :=
  ⟨fun x => ⟨x.val, norm_ne_zero_iff.mp
    ((mem_sphere_zero_iff_norm.mp x.prop).trans_ne one_ne_zero)⟩,by fun_prop⟩
lemma first_inner (i : Fin 3) (x : S3) : first (inner i x) = x.val 0 := by
  simp [first,c,u,inner]
lemma chosen_inner (r : H) (i : Fin 3) (x : S3) : chosen r (inner i x) = root r := by
  simp [chosen,A2.cbrt,weight,c,inner]
lemma own (i : Fin 3) : (read (label i)).comp (inner i) = unitIn := by
  apply map_ext
  intro x
  refine Subtype.ext (A2.veq (first_inner i x) ?_)
  change detector (label i) (inner i x) = x.val 1
  rw [detector,chosen_inner]
  let a := root (label i)
  change x.val 1 * (a ^ 2 + a * a + a ^ 2) * a / 3 + (a - a) = x.val 1
  linear_combination (x.val 1) * root_cube (label i)
def line (a : ℂ) (ha : a ≠ 0) : C(ℂ,A2.P) :=
  ⟨fun t => ⟨!₂[t,a],fun e => ha (congrArg (fun w : V => w 1) e)⟩,by
    apply subtype_mk
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop⟩
def coord : C(S3,ℂ) := ⟨fun x => x.val 0,by fun_prop⟩
lemma other {i j : Fin 3} (h : j ≠ i) :
    (read (label i)).comp (inner j) = (line (root (label j) - root (label i))
      (sub_ne_zero.mpr (root_inj.ne (label.injective.ne h)))).comp coord := by
  have hn := sub_ne_zero.mpr (root_inj.ne (label.injective.ne h))
  have e := A2.Q_factor (label i) (root (label j))
  rw [root_cube,sub_self] at e
  have eq := (mul_eq_zero.mp e).resolve_left hn
  apply map_ext
  intro x
  refine Subtype.ext (A2.veq (first_inner j x) ?_)
  change detector (label i) (inner j x) = root (label j) - root (label i)
  rw [detector,chosen_inner,show z (inner j x) = root (label j) from rfl]
  unfold A2.Q at eq
  rw [eq,mul_zero,zero_mul,zero_div,zero_add]
end FreePlug.Detect
namespace Chiral.Pinch
open DoubleCyl FreePlug LensTower
abbrev shellOuter : C(L3,Cone (seams inner)) := (includeCap (seams inner)).comp outer
abbrev ShellCone := Cone shellOuter
abbrev PlaneCone := Cone (seams face)
def turnLeft : C(Upper,Cone (seams inner)) :=
  desc (seams inner) (seams face) (includeCap (seams inner))
    (constMap _ (vertex (seams inner)))
    ⟨fun z => mid (pt Seams) (seams inner) (z.1,delay (delay (σ z.2))),
      (mid_cont _ _).comp (continuous_fst.prodMk (delay.continuous.comp
        (delay.continuous.comp (unitInterval.continuous_symm.comp continuous_snd))))⟩
    (by intro z; simp [includeCap,rightIn])
    (by intro z; simp [vertex,pt])
def turnRight : C(Upper,PlaneCone) :=
  desc (seams inner) (seams face) (constMap _ (vertex (seams face)))
    (includeCap (seams face))
    ⟨fun z => mid (pt Seams) (seams face) (z.1,delay (delay z.2)),
      (mid_cont _ _).comp (continuous_fst.prodMk
        (delay.continuous.comp (delay.continuous.comp continuous_snd)))⟩
    (by intro z; simp [vertex,pt])
    (by intro z; simp [includeCap,rightIn])
def toShell : C(Cone rim,ShellCone) :=
  desc (pt L3) rim (constMap _ (vertex shellOuter))
    ((includeCap shellOuter).comp turnLeft)
    ⟨mid (pt L3) shellOuter,mid_cont _ _⟩
    (by intro x; rw [coe_mk,mid_zero]; rfl)
    (by intro x; rw [coe_mk,mid_one]; rfl)
def toPlane : C(Cone rim,PlaneCone) :=
  desc (pt L3) rim (constMap _ (vertex (seams face))) turnRight
    (constMap _ (vertex (seams face))) (fun _ => rfl) (fun _ => rfl)
def nestedLevel : C(Cone rim,I) :=
  desc (pt L3) rim (constMap _ 0)
    ⟨level (seams inner) (seams face),level_cont _ _⟩
    (constMap _ 0) (fun _ => rfl) (fun _ => rfl)
lemma delay_twice (t : I) (h : t.val < 3/4) : delay (delay t) = 0 :=
  delay_low (show max 0 (2*t.val-1) < 1/2 from max_lt (by norm_num) (by linarith))
abbrev outerPoint := includeCap shellOuter (vertex (seams inner))
lemma toShell_const (x : Cone rim) (h : 1/4 < (nestedLevel x).val) :
    toShell x = outerPoint := by
  revert h
  apply DoubleCyl.cases (pt L3) rim x
  · intro _ h; change (1:ℝ)/4 < 0 at h; norm_num at h
  · intro y
    change 1/4 < (level (seams inner) (seams face) y).val →
      includeCap shellOuter (turnLeft y) = outerPoint
    apply DoubleCyl.cases (seams inner) (seams face) y
    · intro _ h; change (1:ℝ)/4 < 0 at h; norm_num at h
    · intro _ _; rfl
    · intro z t h
      change 1/4 < t.val.val at h
      have e : (σ t.val).val < 3/4 := by change 1 - t.val.val < 3/4; linarith
      change includeCap shellOuter (mid (pt Seams) (seams inner)
        (z,delay (delay (σ t.val)))) = _
      rw [delay_twice _ e,mid_zero]; rfl
  · intro _ _ h; change (1:ℝ)/4 < 0 at h; norm_num at h
lemma toPlane_const (x : Cone rim) (h : (nestedLevel x).val < 3/4) :
    toPlane x = vertex (seams face) := by
  revert h
  apply DoubleCyl.cases (pt L3) rim x
  · intro _ _; rfl
  · intro y
    change (level (seams inner) (seams face) y).val < 3/4 →
      turnRight y = vertex (seams face)
    apply DoubleCyl.cases (seams inner) (seams face) y
    · intro _ _; rfl
    · intro _ h; change (1:ℝ) < 3/4 at h; norm_num at h
    · intro z t h
      change t.val.val < 3/4 at h
      change mid (pt Seams) (seams face) (z,delay (delay t.val)) = _
      rw [delay_twice _ h,mid_zero]; rfl
  · intro _ _ _; rfl
lemma nested_cover :
    ∃ (U V : Set (Cone rim)) (p : ShellCone) (q : PlaneCone),
      IsOpen U ∧ IsOpen V ∧ U ∪ V = Set.univ ∧
      (∀ x ∈ U, toShell x = p) ∧ (∀ x ∈ V, toPlane x = q) := by
  have hc : Continuous (fun x => (nestedLevel x).val) :=
    continuous_subtypeVal.comp nestedLevel.continuous
  refine ⟨{x | 1/4 < (nestedLevel x).val},{x | (nestedLevel x).val < 3/4},_,_,
    isOpen_lt continuous_const hc,isOpen_lt hc continuous_const,?_,toShell_const,toPlane_const⟩
  rw [Set.eq_univ_iff_forall]
  intro x
  exact (lt_or_ge (1/4) (nestedLevel x).val).imp_right (fun h => by
    change (nestedLevel x).val < 3/4
    linarith)
end Chiral.Pinch
namespace Chiral.Relative
open CapHomology
variable {B Y Z : Type} [TopologicalSpace B] [TopologicalSpace Y] [TopologicalSpace Z]
lemma orthogonal (f : C(B,Y)) (g : C(B,Z)) (p : Y) (q : Z) (U V : Set B)
    (hU : IsOpen U) (hV : IsOpen V) (cov : U ∪ V = Set.univ)
    (hf : ∀ x ∈ U, f x = p) (hg : ∀ x ∈ V, g x = q)
    (a : H4 B) (φ : Module.Dual ℚ (H2 Y)) (ψ : Module.Dual ℚ (H2 Z)) :
    (pushAt 2 g).dualMap ψ
      (capH4 B a ((pushAt 2 f).dualMap φ)) = 0 := by
  obtain ⟨t,ht,rfl⟩ := exists_class4 a
  obtain ⟨u,v,w,hw⟩ := Mesh.Radial.split U V 4 hU hV cov t ht
  let s := u ≫ Mesh.Radial.incl 4 U + v ≫ Mesh.Radial.incl 4 V
  let K := chainOf B
  have eq : w ≫ K.d 5 4 = s - t := hw.symm
  have hs : s ≫ K.d 4 3 = 0 := by
    rw [← sub_add_cancel s t,← eq,add_comp,
      assoc,d_comp_d,comp_zero,ht,zero_add]
  rw [capH4_class4,← capMap_congr s hs t ht w eq]
  exact capMap_mixed s hs f g p q U V hf hg u v rfl φ ψ
end Chiral.Relative
namespace Chiral.Pinch
open CapHomology Relative DoubleCyl GlueCover
variable {L W A : Type} [TopologicalSpace L] [TopologicalSpace W] [TopologicalSpace A]
  (f : C(Fin 2 × L,W)) (g : C(L,A))
lemma separated {i j : Fin 2} (h : i ≠ j) (a : H4 (D f (two g)))
    (φ ψ : Module.Dual ℚ (H2 (Cone g))) :
    (pushAt 2 (pinch f g j)).dualMap ψ
      (capH4 _ a ((pushAt 2 (pinch f g i)).dualMap φ)) = 0 :=
  orthogonal (pinch f g i) (pinch f g j) (vertex g) (vertex g) (off f g i) (off f g j)
    (open_off f g i) (open_off f g j) (off_cover f g i j h)
    (fun _ h => pinch_off f g i h) (fun _ h => pinch_off f g j h) a φ ψ
end Chiral.Pinch
namespace Chiral.Cap.Principal
open LensTower LensTower.Cyclic FreePlug GlueCover DoubleCyl
variable (R : SmoothData) {b : R.surgery.trace.W}
  (χ : FundamentalGroup R.surgery.trace.W b →* Deck) (hs : Surjective χ)
def shift (k : Deck) : C(Total χ,Total χ) where
  toFun x := ⟨x.point,k * x.tag⟩
  continuous_toFun := by
    apply continuous_def.mpr
    intro S hS
    rw [Cyclic.open_iff] at hS ⊢
    intro z hz
    obtain ⟨U,hU,hu,h⟩ := hS ⟨z.point,k*z.tag⟩ hz
    refine ⟨U,hU,hu,?_⟩
    intro y γ hγ
    change (⟨y,k * (z.tag * wt χ (Path.Homotopic.Quotient.mk γ))⟩ : Total χ) ∈ S
    rw [← mul_assoc]
    exact h y γ hγ
lemma shift_one (x : Total χ) : shift R χ 1 x = x := by simp [shift]
lemma shift_mul (k m : Deck) (x : Total χ) :
    shift R χ (k*m) x = shift R χ k (shift R χ m x) := by simp [shift,mul_assoc]
lemma shift_cancel (x : Total χ) {k m : Deck} (e : shift R χ k x = shift R χ m x) :
    k = m := mul_right_cancel (congrArg Total.tag e)
lemma edge (i : Fin 2) :
    Cartesian (ends R χ hs i) (bottom R.surgery.trace i) lens (drop R.surgery.trace χ) :=
  (liftEnd R.surgery.trace χ hs i).choose_spec
lemma lensChoice (i : Fin 2) (k : Deck) :
    ∃ c : LensTower.C, ∀ z : L3, ends R χ hs i (c • z) = shift R χ k (ends R χ hs i z) := by
  let e := ends R χ hs i
  let z := arbitrary L3
  obtain ⟨w,⟨h₁,h₂⟩,_⟩ := (edge R χ hs i).fiber (lens z) (shift R χ k (e z))
    ((edge R χ hs i).comm z)
  obtain ⟨c,hc⟩ := lensCover.apply_eq_iff_mem_orbit.mp h₁
  refine ⟨c,?_⟩
  have h : (fun x : L3 => e (c • x)) = (fun x : L3 => shift R χ k (e x)) := by
    apply (HandleChart.cyclicCover (R.surgery.trace.A false) χ).eq_of_comp_eq
      (e.continuous.comp (continuous_const_smul c)) ((shift R χ k).continuous.comp e.continuous)
      _ z ((congrArg e hc).trans h₂)
    funext x
    change drop R.surgery.trace χ (ends R χ hs i (c • x)) = drop R.surgery.trace χ (ends R χ hs i x)
    rw [← (edge R χ hs i).comm,← (edge R χ hs i).comm]
    exact congrArg (bottom R.surgery.trace i) (lensCover.map_smul c)
  exact congrFun h
lemma plugChoice (c : LensTower.C) :
    ∃ h : H, ∀ z : L3, rim (c • z) = h • rim z := by
  have hp : IsQuotientCoveringMap FreePlug.π H := quotCover inner_map face_map
  have same (z : L3) : FreePlug.π (rim (c • z)) = FreePlug.π (rim z) := by
    rw [← capComm,← capComm]
    exact congrArg lowRim (lensCover.map_smul c)
  let z := arbitrary L3
  obtain ⟨h,hh⟩ := hp.apply_eq_iff_mem_orbit.mp (same z)
  refine ⟨h,?_⟩
  have he : (fun x : L3 => rim (c • x)) = (fun x : L3 => h • rim x) := by
    apply hp.isCoveringMap.eq_of_comp_eq
      (rim.continuous.comp (continuous_const_smul c)) (rim.continuous.const_smul h) _ z hh.symm
    funext x
    exact (same x).trans (hp.map_smul h).symm
  exact congrFun he
lemma lensUnique (i : Fin 2) (c d : LensTower.C)
    (h : ∀ z : L3, ends R χ hs i (c • z) = ends R χ hs i (d • z)) : c = d := by
  let z := arbitrary L3
  have hc : lens (c • z) = lens z := lensCover.map_smul c
  have hd : lens (d • z) = lens z := lensCover.map_smul d
  exact right_cancel c d z
    (((edge R χ hs i).fiber (lens z) (ends R χ hs i (d • z))
      ((congrArg (bottom R.surgery.trace i) hd.symm).trans ((edge R χ hs i).comm _))).unique
       ⟨hc,h z⟩ ⟨hd,rfl⟩)
def seamHom (i : Fin 2) : Deck →* LensTower.C where
  toFun k := (lensChoice R χ hs i k).choose
  map_one' := by
    apply lensUnique R χ hs i
    intro z
    rw [(lensChoice R χ hs i 1).choose_spec,one_smul,shift_one]
  map_mul' k m := by
    apply lensUnique R χ hs i
    intro z
    rw [mul_smul,(lensChoice R χ hs i (k*m)).choose_spec,
      (lensChoice R χ hs i k).choose_spec,(lensChoice R χ hs i m).choose_spec,shift_mul]
lemma end_shift (i : Fin 2) (k : Deck) (z : L3) :
    ends R χ hs i (seamHom R χ hs i k • z) = shift R χ k (ends R χ hs i z) :=
  (lensChoice R χ hs i k).choose_spec z
lemma seam_inj (i : Fin 2) : Injective (seamHom R χ hs i) := by
  intro k m h
  let z := arbitrary L3
  apply shift_cancel R χ (ends R χ hs i z)
  rw [← end_shift,← end_shift,h]
def plugHom (i : Fin 2) : Deck →* H where
  toFun k := (plugChoice (seamHom R χ hs i k)).choose
  map_one' := by
    let z := arbitrary L3
    apply right_cancel _ _ (rim z)
    rw [← (plugChoice _).choose_spec,map_one,one_smul,one_smul]
  map_mul' k m := by
    let z := arbitrary L3
    apply right_cancel _ _ (rim z)
    rw [mul_smul,← (plugChoice _).choose_spec,← (plugChoice _).choose_spec,
      ← (plugChoice _).choose_spec,map_mul,mul_smul]
lemma rim_shift (i : Fin 2) (k : Deck) (z : L3) :
    rim (seamHom R χ hs i k • z) = plugHom R χ hs i k • rim z :=
  (plugChoice _).choose_spec z
lemma plug_inj (i : Fin 2) : Injective (plugHom R χ hs i) := by
  intro k m h
  let z := arbitrary L3
  apply seam_inj R χ hs i
  apply right_cancel _ _ z
  apply rim_inj
  rw [rim_shift,rim_shift,h]
section
variable {K X : Type} [Group K] [TopologicalSpace X] [MulAction K X] [ContinuousConstSMul K X]
  (a : Fin 2 → Deck →* K)
def patch (k : Deck) : C(Fin 2 × X,Fin 2 × X) :=
  ⟨fun z => (z.1,a z.1 k • z.2),continuous_prod_of_discrete_left.mpr
    fun i => continuous_const.prodMk (continuous_const_smul (a i k))⟩
lemma patch_one (x : Fin 2 × X) : patch a 1 x = x := by simp [patch]
lemma patch_mul (k m : Deck) (x : Fin 2 × X) :
    patch a (k*m) x = patch a k (patch a m x) := by simp [patch,mul_smul]
lemma patch_free [IsCancelSMul K X] (hi : ∀ i, Injective (a i)) (x : Fin 2 × X)
    {k m : Deck} (h : patch a k x = patch a m x) : k = m :=
  hi x.1 (right_cancel _ _ x.2 (congrArg Prod.snd h))
end
abbrev traceSide := both (ends R χ hs)
abbrev capSide := two rim
def step (k : Deck) : C(Top R χ hs, Top R χ hs) :=
  desc (traceSide R χ hs) capSide
    ⟨left _ _ ∘ shift R χ k,(left_cont _ _).comp (shift R χ k).continuous⟩
    ⟨right _ _ ∘ patch (plugHom R χ hs) k,
      (right_cont _ _).comp (patch (plugHom R χ hs) k).continuous⟩
    ⟨fun z => mid _ _ (patch (seamHom R χ hs) k z.1,z.2),
      (mid_cont _ _).comp (((patch (seamHom R χ hs) k).continuous.comp continuous_fst).prodMk
        continuous_snd)⟩
    (by rintro ⟨i,z⟩; simp only [coe_mk,mid_zero]; exact congrArg (left _ _) (end_shift R χ hs i k z))
    (by rintro ⟨i,z⟩; simp only [coe_mk,mid_one]
        exact congrArg (right _ _) (congrArg (Prod.mk i) (rim_shift R χ hs i k z)))
lemma step_left (k : Deck) (w : Total χ) :
    step R χ hs k (left _ _ w) = left _ _ (shift R χ k w) := rfl
lemma step_right (k : Deck) (y : Fin 2 × Upper) :
    step R χ hs k (right _ _ y) = right _ _ (patch (plugHom R χ hs) k y) := rfl
lemma step_center (k : Deck) (z : Fin 2 × L3) (t : J) :
    step R χ hs k (center _ _ z t) = center _ _ (patch (seamHom R χ hs) k z) t := by
  rw [← mid_center]
  unfold step
  rw [desc_mid]
  exact mid_center _ _ _ _
lemma step_one (x : Top R χ hs) : step R χ hs 1 x = x := by
  apply DoubleCyl.cases _ _ x
  · intro w; rw [step_left,shift_one]
  · intro y; rw [step_right,patch_one]
  · intro z t; rw [step_center,patch_one]
lemma step_mul (k m : Deck) (x : Top R χ hs) :
    step R χ hs (k*m) x = step R χ hs k (step R χ hs m x) := by
  apply DoubleCyl.cases _ _ x
  · intro w; rw [step_left,step_left,step_left,shift_mul]
  · intro y; rw [step_right,step_right,step_right,patch_mul]
  · intro z t; rw [step_center,step_center,step_center,patch_mul]
lemma step_free (x : Top R χ hs) {k m : Deck}
    (e : step R χ hs k x = step R χ hs m x) : k = m := by
  revert e
  apply DoubleCyl.cases _ _ x
  · intro w h
    exact shift_cancel R χ w (Sum.inl.inj h)
  · intro y h
    exact patch_free _ (plug_inj R χ hs) y (Sum.inl.inj (Sum.inr.inj h))
  · intro z t h
    rw [step_center,step_center] at h
    exact patch_free _ (seam_inj R χ hs) z
      (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h))).1
lemma step_preserves (k : Deck) (x : Top R χ hs) :
    projection R χ hs (step R χ hs k x) = projection R χ hs x := by
  unfold projection
  apply DoubleCyl.cases _ _ x
  · intro w; rfl
  · rintro ⟨i,a⟩
    rw [step_right,project_right,project_right]
    exact congrArg (right _ _) (congrArg (Prod.mk i)
      (quot_smul H (seams inner) (seams face) (plugHom R χ hs i k) a))
  · rintro ⟨i,z⟩ t
    rw [step_center,project_center,project_center]
    exact congrArg (fun l => center _ _ (i,l) t)
      (show lens (seamHom R χ hs i k • z) = lens z from lensCover.map_smul _)
lemma cardDeck : card Deck = 3 := Nat.card_zmod 3
def generator : Deck := Multiplicative.ofAdd (1 : ZMod 3)
lemma generator_ne : generator ≠ 1 := by
  change (1 : ZMod 3) ≠ 0
  exact one_ne_zero
lemma onto : Surjective (projection R χ hs) := by
  intro x
  have h : card (projection R χ hs ⁻¹' {x}) ≠ 0 := by rw [Cap.degree]; decide
  obtain ⟨z,hz⟩ := Nat.card_pos_iff.mp (Nat.pos_of_ne_zero h) |>.1
  exact ⟨z,hz⟩
lemma fiber (x y : Top R χ hs) :
    projection R χ hs x = projection R χ hs y ↔ ∃ k, step R χ hs k y = x := by
  refine ⟨fun eq => ?_,by rintro ⟨k,rfl⟩; exact step_preserves R χ hs k y⟩
  let F := ↥(projection R χ hs ⁻¹' {projection R χ hs y})
  let f : Deck → F := fun k => ⟨step R χ hs k y,step_preserves R χ hs k y⟩
  have h : card F = 3 := Cap.degree R χ hs _
  have : Finite F := Nat.finite_of_card_ne_zero (by rw [h]; decide)
  have hf := (Nat.bijective_iff_injective_and_card f).mpr
    ⟨fun _ _ e => step_free R χ hs y (congrArg Subtype.val e),cardDeck.trans h.symm⟩
  obtain ⟨k,he⟩ := hf.surjective ⟨x,eq⟩
  exact ⟨k,congrArg Subtype.val he⟩
abbrev action : MulAction Deck (Top R χ hs) where
  smul k := step R χ hs k
  one_smul := step_one R χ hs
  mul_smul := step_mul R χ hs
lemma principal :
    letI := action R χ hs
    IsQuotientCoveringMap (projection R χ hs) Deck := by
  let _ := action R χ hs
  have := totalCompact R χ hs
  have := totalHaus R χ hs
  have : IsCancelSMul Deck (Top R χ hs) := ⟨fun _ _ x h => step_free R χ hs x h⟩
  have : ContinuousConstSMul Deck (Top R χ hs) := ⟨fun k => (step R χ hs k).continuous⟩
  exact ((Cap.covering R χ hs).isQuotientMap
    (onto R χ hs)).isQuotientCoveringMap_of_properlyDiscontinuousSMul (fiber R χ hs _ _)
end Chiral.Cap.Principal
namespace Chiral
namespace Relative
open CapHomology
lemma push4_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (p : C(X,Y)) (q : C(Y,Z)) (x : H4 X) :
    push4 q (push4 p x) = push4 (q.comp p) x := by
  exact pushAt_comp p q x
lemma capH4_degree {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p : C(X,Y)) (x : H4 X) (y : H4 Y) (d : ℚ) (h : push4 p x = d • y)
    (φ ψ : Module.Dual ℚ (H2 Y)) :
    (pushAt 2 p).dualMap ψ
        (capH4 X x ((pushAt 2 p).dualMap φ)) =
      d * ψ (capH4 Y y φ) := by
  rw [← capH4_push_eval,h,map_smul,LinearMap.smul_apply,map_smul,smul_eq_mul]
end Relative
namespace Cap
open LensTower LensTower.Cyclic FreePlug Pinch Relative
open CapHomology hiding Deck
variable (R : SmoothData) {b : R.surgery.trace.W}
  (χ : FundamentalGroup R.surgery.trace.W b →* Deck) (hs : Surjective χ)
def transferChains : chainOf (Base R) ⟶ chainOf (Top R χ hs) :=
  letI := Principal.action R χ hs
  (3 : ℚ) • (quotDeck (Principal.principal R χ hs)).transfer
lemma transferChains_projection :
    transferChains R χ hs ≫ inc (projection R χ hs) =
      (3 : ℚ) • 𝟙 (chainOf (Base R)) := by
  let _ := Principal.action R χ hs
  let d := quotDeck (Principal.principal R χ hs)
  have he := d.transfer_projection
  unfold transferChains
  erw [smul_comp,he]
  rfl
def transfer4 : H4 (Base R) →ₗ[ℚ] H4 (Top R χ hs) :=
  (homologyMap (transferChains R χ hs) 4).hom
lemma push4_transfer4 (u : H4 (Base R)) :
    push4 (projection R χ hs) (transfer4 R χ hs u) = (3 : ℚ) • u := by
  change (homologyMap (transferChains R χ hs) 4 ≫
    homologyMap (inc (projection R χ hs)) 4).hom u = _
  rw [← homologyMap_comp,transferChains_projection]
  change ((homologyFunctor CapHomology.V (.down ℕ) 4).map _).hom u = _
  erw [Functor.map_smul,(homologyFunctor CapHomology.V (.down ℕ) 4).map_id]
  rfl
end Cap
end Chiral
namespace Chiral.Cap
section
open LensTower LensTower.Cyclic FreePlug GlueCover DoubleCyl
variable (R : SmoothData) {b : R.surgery.trace.W}
  (χ : FundamentalGroup R.surgery.trace.W b →* Deck) (hs : Surjective χ)
abbrev Model := EuclideanSpace ℝ (Fin 4)
abbrev liftCharts {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace Model Y] {f : X → Y} (hf : IsLocalHomeomorph f) : ChartedSpace Model X :=
  letI : ChartedSpace Y X := {
    atlas := Set.univ
    chartAt := fun x => (hf.localInverseAt x).symm
    mem_chart_source := fun _ => hf.self_mem_localInverseAt_target
    chart_mem_atlas := fun _ => Set.mem_univ _ }
  ChartedSpace.comp Model Y X
end
section
open CapHomology LensTower LensTower.Cyclic FreePlug GlueCover DoubleCyl Module
open Calibration
lemma twice {A : Type} [TopologicalSpace A] (h : AtMost (H2 A) 3) :
    AtMost (H2 (Fin 2 × A)) 6 := by
  have := h.finite
  refine ⟨Module.Finite.equiv (splitTwo A).symm,?_⟩
  rw [(splitTwo A).finrank_eq,finrank_prod]
  exact Nat.add_le_add h.rank h.rank
variable (R : SmoothData) {b : R.surgery.trace.W}
  (χ : FundamentalGroup R.surgery.trace.W b →* Deck) (hs : Surjective χ)
lemma spaces (h : AtMost (H2 Upper) 3) :
    AtMost (H2 (Base R)) 7 ∧ AtMost (H2 (Top R χ hs)) 9 := by
  have := Cyclic.pathConnected χ hs
  obtain ⟨d,u⟩ := (R.surgery.trace.A false).rankBounds
    (HandleChart.cyclicCover (R.surgery.trace.A false) χ) (Cyclic.degree χ)
  exact ⟨DoubleCyl.bound _ _ (CapCover.copies 2 1 Mesh.lens_nine.h₁) d
    (twice (lowerBound h)), DoubleCyl.bound _ _ (CapCover.copies 2 1 Mesh.lens_three.h₁)
      u (twice h)⟩
end
end Chiral.Cap
namespace Chiral
open Module
open CapHomology LensTower LensTower.Cyclic FreePlug Calibration Relative
namespace Cap
variable (R : SmoothData) {b : R.surgery.trace.W}
  (χ : FundamentalGroup R.surgery.trace.W b →* Deck) (hs : Surjective χ)
lemma capped_ranks :
    AtMost (H2 (Base R)) 7 ∧ AtMost (H2 (Top R χ hs)) 9 :=
  spaces R χ hs FreePlug.plug_bounds.1
end Cap
end Chiral
namespace Chiral.Cap
open LensTower LensTower.Cyclic FreePlug Pinch Relative
open CapHomology hiding Deck
def coneDescend : Module.Dual ℚ (H2 (Cone rim)) →ₗ[ℚ] Module.Dual ℚ (H2 (Cone lowRim)) :=
  coneIso.symm.toLinearMap.dualMap
lemma pull_coneDescend (φ : Module.Dual ℚ (H2 (Cone rim))) :
    (pushAt 2 coneProjection).dualMap (coneDescend φ) = φ := by
  apply LinearMap.ext
  intro x
  change φ (coneIso.symm (pushAt 2 coneProjection x)) = φ x
  rw [← coneIso_apply,coneIso.symm_apply_apply]
end Chiral.Cap
namespace Chiral.Pinch
open DoubleCyl FreePlug LensTower
variable {L A : Type} [TopologicalSpace L] [TopologicalSpace A]
  (g : C(L,A)) (r : C(A,A)) (s : C(L,L)) (comm : ∀ x, r (g x) = g (s x))
def rotateCone (comm : ∀ x, r (g x) = g (s x)) : C(Cone g,Cone g) :=
  desc (pt L) g (constMap _ (vertex g)) ((includeCap g).comp r)
    ⟨fun z => mid (pt L) g (s z.1,z.2),
      (mid_cont _ _).comp ((s.continuous.comp continuous_fst).prodMk continuous_snd)⟩
    (by intro l; rw [coe_mk,mid_zero]; rfl)
    (by intro l; rw [coe_mk,mid_one,ContinuousMap.comp_apply,comm]; rfl)
lemma rotate_center (l : L) (t : J) :
    rotateCone g r s comm (center (pt L) g l t) = center (pt L) g (s l) t := by
  rw [← mid_center,rotateCone,desc_mid,coe_mk,mid_center]
lemma rotate_cube (hin : Injective g) (hr : ∀ x, r (r (r x)) = x)
    (x : Cone g) :
    rotateCone g r s comm (rotateCone g r s comm (rotateCone g r s comm x)) = x := by
  apply DoubleCyl.cases (pt L) g x
  · rintro ⟨⟩; rfl
  · intro a
    exact congrArg (includeCap g) (hr a)
  · intro l t
    have h : s (s (s l)) = l := by
      apply hin
      rw [← comm,← comm,← comm,hr]
    rw [rotate_center,rotate_center,rotate_center,h]
lemma restr_rotation (hg : IsEmbedding g) (h : ∀ x, r (g x) ∈ Set.range g) :
    ∃ v : C(L,L), ∀ x, r (g x) = g (v x) := by
  choose v hv using h
  have c : Continuous v := by
    rw [hg.continuous_iff]
    convert r.continuous.comp g.continuous using 1
    exact funext hv
  exact ⟨⟨v,c⟩,fun x => (hv x).symm⟩
def sheet (h : H) : C(Shell,Shell) :=
  ⟨fun p => ⟨(p.val.1,p.val.2.1,root h * p.val.2.2),by
    change (root h * p.val.2.2)^3 = rhs p.val.1 p.val.2.1
    rw [mul_pow,root_cube,one_mul,p.prop]⟩,by fun_prop⟩
lemma sheet_cube (h : H) (x : Shell) : sheet h (sheet h (sheet h x)) = x := by
  refine Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_))
  change root h * (root h * (root h * x.val.2.2)) = x.val.2.2
  rw [← mul_assoc,← mul_assoc,← sq,← pow_succ,root_cube,one_mul]
lemma innerEmbeddingAll : IsEmbedding (seams inner) := by
  refine ((seams inner).continuous.isClosedEmbedding ?_).isEmbedding
  rintro ⟨i,x⟩ ⟨j,y⟩ he
  exact Prod.ext ((inner_eq_iff i j x y).mp he).1 ((inner_eq_iff i j x y).mp he).2
lemma inner_res (h : H) :
    ∃ v : C(Seams,Seams), ∀ x, sheet h (seams inner x) = seams inner (v x) := by
  apply restr_rotation _ _ innerEmbeddingAll
  intro x
  obtain ⟨i,y,e⟩ := (mem_inner_iff (sheet h (seams inner x))).mpr rfl
  exact ⟨(i,y),e⟩
lemma outer_res (h : H) : ∃ v : C(L3,L3), ∀ x, sheet h (outer x) = outer (v x) := by
  apply restr_rotation _ _ outerEmbedding.isEmbedding
  intro x
  apply (mem_outer_iff _).mpr
  exact (mem_outer_iff (outer x)).mp ⟨x,rfl⟩
def innerRot (h : H) : C(Cone (seams inner),Cone (seams inner)) :=
  rotateCone (seams inner) (sheet h) _ (inner_res h).choose_spec
lemma outer_comm (h : H) (x : L3) :
    innerRot h (shellOuter x) = shellOuter ((outer_res h).choose x) :=
  congrArg (includeCap (seams inner)) ((outer_res h).choose_spec x)
def spinCone (h : H) : C(ShellCone,ShellCone) :=
  rotateCone shellOuter (innerRot h) _ (outer_comm h)
lemma spinCone_cube (h : H) (x : ShellCone) :
    spinCone h (spinCone h (spinCone h x)) = x := by
  apply rotate_cube
  · intro x y e
    apply outer_inj
    change Sum.inr (Sum.inl (outer x) : Shell ⊕ Seams × J) =
      (Sum.inr (Sum.inl (outer y)) : Unit ⊕ Shell ⊕ Seams × J) at e
    exact Sum.inl.inj (Sum.inr.inj e)
  · exact rotate_cube _ _ _ _ innerEmbeddingAll.injective (sheet_cube h)
def sheetIn : C(Shell,ShellCone) := (includeCap shellOuter).comp (includeCap (seams inner))
lemma spin_sheet (h : H) (x : Shell) : spinCone h (sheetIn x) = sheetIn (sheet h x) := rfl
open CapHomology Relative
abbrev spinDual (h : H) := (pushAt 2 (spinCone h)).dualMap
end Chiral.Pinch
namespace FreePlug.Surfaces
open LensTower
lemma three {u v w : ℂ} (h : u + v + w = 0)
    (s : ‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2 = 5) : ‖u‖ ^ 2 ≤ 10 / (3 : ℝ) := by
  have en : u = -(v+w) := eq_neg_of_add_eq_zero_left (by rw [← add_assoc,h])
  have e : ‖u‖ ≤ ‖v‖ + ‖w‖ := by rw [en,norm_neg]; exact norm_add_le _ _
  have a := pow_le_pow_left₀ (norm_nonneg _) e 2
  nlinarith [sq_nonneg (‖v‖ - ‖w‖)]
lemma line_bound (x : F) (h : ∑ i, x i = 0)
    (s : ∑ i, ‖x i‖ ^ 2 = 5) (i : Fin 3) : ‖x i‖ ^ 2 ≤ 10 / (3 : ℝ) := by
  rw [Fin.sum_univ_three] at h s
  fin_cases i
  · exact three h s
  · exact three (u := x 1) (v := x 0) (w := x 2) (by rw [add_comm _ (x 0)]; exact h) (by linarith)
  · exact three (u := x 2) (v := x 0) (w := x 1) (by rw [add_assoc,add_comm]; exact h) (by linarith)
def lineRep (x : F) (h : ∑ i, x i = 0) (s : ∑ i, ‖x i‖ ^ 2 = 5) : Frame :=
  ⟨x,(frame_iff x).mpr ⟨fun i => by nlinarith [line_bound x h s i],s⟩⟩
end FreePlug.Surfaces
namespace Chiral.Pinch
section
open DoubleCyl FreePlug LensTower
def CP2 := Projectivization ℂ F
abbrev Punctured := {v : F // v ≠ 0}
def project : Punctured → CP2 := Projectivization.mk' ℂ
instance : TopologicalSpace CP2 := TopologicalSpace.coinduced project inferInstance
lemma project_quot : IsQuotientMap project := by
  refine ⟨⟨rfl⟩,?_⟩
  intro x
  change Projectivization ℂ F at x
  exact ⟨⟨x.rep,x.rep_ne_zero⟩,Projectivization.mk_rep x⟩
lemma frame_ne_zero (v : Frame) : v.val ≠ 0 := by
  intro h
  have e := ((frame_iff _).mp v.prop).2
  simp [h] at e
def coordinates (v : Frame) : Punctured := ⟨v.val,frame_ne_zero v⟩
def planeIn : C(Plane,CP2) := by
  let f : Plane → CP2 := Quotient.lift (fun v => project (coordinates v)) (by
    intro v w h
    obtain ⟨z,hz⟩ := (qeq v w).mp (Quotient.sound h)
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨z.val,congrArg Subtype.val hz⟩)
  refine ⟨f,FreePlug.quotient.continuous_iff.mpr ?_⟩
  exact project_quot.continuous.comp (continuous_subtypeVal.subtype_mk _ :
    Continuous coordinates)
end
section
open DoubleCyl FreePlug FreePlug.Surfaces LensTower Metric
lemma planeIn_inj : Injective planeIn := by
  intro x y h
  obtain ⟨v,rfl⟩ := FreePlug.quotient.surjective x
  obtain ⟨w,rfl⟩ := FreePlug.quotient.surjective y
  obtain ⟨z,hz⟩ := (Projectivization.mk_eq_mk_iff' ℂ v.val w.val
    (frame_ne_zero v) (frame_ne_zero w)).mp h
  have hv := ((frame_iff _).mp v.prop).2
  have hw := ((frame_iff _).mp w.prop).2
  rw [← hz] at hv
  simp only [Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,← Finset.mul_sum,hw] at hv
  have hu : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  exact (qeq v w).mpr ⟨⟨z,mem_sphere_zero_iff_norm.mpr hu⟩,Subtype.ext hz⟩
end
end Chiral.Pinch
namespace Chiral.LocalForm
open Pinch Relative FreePlug LensTower
open CapHomology hiding Deck
open Calibration
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
abbrev Dual (X : Type) [TopologicalSpace X] := Module.Dual ℚ (H2 X)
abbrev pull (f : C(X,Y)) := (pushAt 2 f).dualMap
def sqr (c : H4 X) (a : Dual X) := a (capH4 X c a)
lemma pull_sqr (f : C(X,Y)) (c : H4 X) (a : Dual Y) :
    sqr c (pull f a) = sqr (push4 f c) a :=
  (capH4_push_eval f c a a).symm
lemma add_sqr (c : H4 X) (a b : Dual X)
    (h : a (capH4 X c b) = 0) (k : b (capH4 X c a) = 0) :
    sqr c (a+b) = sqr c a + sqr c b := by
  simp [sqr,map_add,h,k]
lemma smul_sqr (c : H4 X) (x : ℚ) (a : Dual X) :
    sqr c (x • a) = x^2 * sqr c a := by
  simp only [sqr,map_smul,LinearMap.smul_apply,smul_eq_mul]
  ring
variable (h : H) (a : Dual ShellCone)
variable (b : Dual CP2)
lemma separate (c : H4 (Cone rim)) (f : Dual ShellCone) (g : Dual PlaneCone) :
    sqr c (pull toShell f + pull toPlane g) =
      sqr (push4 toShell c) f + sqr (push4 toPlane c) g := by
  obtain ⟨U,V,p,q,hU,hV,cov,hp,hq⟩ := nested_cover
  rw [← pull_sqr,← pull_sqr]
  exact add_sqr _ _ _
    (orthogonal toPlane toShell q p V U hV hU (by rw [Set.union_comm,cov]) hq hp c g f)
    (orthogonal toShell toPlane p q U V hU hV cov hp hq c f g)
end Chiral.LocalForm
namespace Chiral.Pinch
open CapHomology Relative
open DoubleCyl
variable {L A : Type} [TopologicalSpace L] [TopologicalSpace A] (g : C(L,A))
lemma overlap_inc :
    OpenCover.right (U (pt L) g) (DoubleCyl.V (pt L) g) ≫ ofHom (rV (pt L) g) =
      ofHom (rO (pt L) g) ≫ ofHom g := by
  apply TopCat.hom_ext
  apply map_ext
  intro x
  obtain ⟨⟨l,t⟩,rfl⟩ := (band (pt L) g).symm.surjective x
  rfl
lemma boundary_mono (hz : IsZero (H4 A)) :
    ∃ d : H4 (Cone g) ⟶ homologyOf L 3,
      Mono d ∧ d ≫ homologyMap (singular.map (ofHom g)) 3 = 0 := by
  let s := U (pt L) g
  let t := DoubleCyl.V (pt L) g
  let i := singular.map (OpenCover.left s t)
  let j := singular.map (OpenCover.right s t)
  let e := glueExact i j
  have z := sumZero 4 ((contractibleHomol Q Unit 4 (by decide)).of_iso (homologyIso (eU (pt L) g) 4))
    (hz.of_iso (homologyIso (eV (pt L) g) 4))
  let δ : (OpenCover.small s t).homology 4 ⟶ homologyOf ↥(s ∩ t) 3 :=
    e.δ 4 3 rfl
  have hδ : Mono δ := e.mono_δ 4 3 rfl z
  have := OpenCover.quasi_cmp s t (openU _ _) (openV _ _) (union _ _)
  let a := isoOfQuasiIsoAt (OpenCover.comparison s t) 4
  let b := homologyIso (overlap (pt L) g) 3
  have ej : δ ≫ homologyMap j 3 = 0 := by
    have k := congrArg (fun y => y ≫ homologyMap (-biprod.snd :
      (chainOf ↥s ⊞ chainOf ↥t) ⟶ _) 3) (e.δ_comp 4 3 rfl)
    change (δ ≫ homologyMap (biprod.lift i (-j)) 3) ≫ _ = _ at k
    erw [assoc,← homologyMap_comp,comp_neg,biprod.lift_snd,
      neg_neg,zero_comp] at k
    exact k
  refine ⟨a.inv ≫ δ ≫ b.hom,by infer_instance,?_⟩
  have eq : b.hom ≫ homologyMap (singular.map (ofHom g)) 3 =
      homologyMap j 3 ≫ homologyMap (singular.map (ofHom (rV (pt L) g))) 3 := by
    change homologyMap (singular.map (ofHom (rO (pt L) g))) 3 ≫ _ = _
    unfold j s t
    rw [← homologyMap_comp,← homologyMap_comp,← singular.map_comp,← singular.map_comp,
      overlap_inc]
  erw [assoc,assoc,eq,← assoc (δ),ej,
    zero_comp,comp_zero]
end Chiral.Pinch
namespace FreePlug.Detect
open LensTower
section
open CapHomology
open Chiral.Relative
def back : C(A2.P,S3) :=
  ⟨fun y => ⟨‖y.val‖⁻¹ • y.val,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,norm_inv,norm_eq_abs,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr y.prop)])⟩,
   subtype_mk ((continuous_subtypeVal.norm.inv₀
    (fun y : A2.P => norm_ne_zero_iff.mpr y.prop)).smul continuous_subtypeVal) _⟩
lemma back_own (i : Fin 3) :
    (back.comp (read (label i))).comp (inner i) = idMap S3 := by
  rw [ContinuousMap.comp_assoc,own]
  apply map_ext
  intro x
  exact Subtype.ext (show ‖x.val‖⁻¹ • x.val = x.val by
    rw [mem_sphere_zero_iff_norm.mp x.prop,inv_one,one_smul])
abbrev run (i : Fin 3) := homologyMap
  (singular.map (ofHom (back.comp (read (label i))))) 3
lemma pick (i j : Fin 3) :
    homologyMap (singular.map (ofHom (inner j))) 3 ≫ run i =
      if j = i then 𝟙 _ else 0 := by
  unfold run
  rw [← homologyMap_comp,← singular.map_comp]
  change homologyMap (singular.map (ofHom
    ((back.comp (read (label i))).comp (inner j)))) 3 = _
  split_ifs with h
  · subst j
    rw [back_own,show ofHom (idMap S3) = 𝟙 _ from rfl,
      singular.map_id,homologyMap_id]
  rw [ContinuousMap.comp_assoc,other h]
  let b := line (root (label j) - root (label i)) (sub_ne_zero.mpr (root_inj.ne (label.injective.ne h)))
  change homologyMap (singular.map (ofHom coord ≫ ofHom (back.comp b))) 3 = _
  rw [singular.map_comp,homologyMap_comp,(contractibleHomol Q ℂ 3 (by decide)).eq_of_tgt
    (homologyMap (singular.map (ofHom coord)) 3) 0,zero_comp]
abbrev joint : Components.space 3 S3 ⟶ TopCat.of Shell := ofHom (seams inner)
abbrev jointMap := homologyMap (singular.map joint) 3
lemma read_component (i : Fin 3) :
    jointMap ≫ run i = homologyMap (Components.take S3 i) 3 := by
  have e := Components.homol_reassemble 3 S3 3
  have k (j : Fin 3) :
      homologyMap (singular.map (Components.incl S3 j)) 3 ≫ jointMap =
        homologyMap (singular.map (ofHom (inner j))) 3 := by
    rw [jointMap,← homologyMap_comp,← singular.map_comp]
    rfl
  rw [← Category.id_comp (jointMap ≫ run i)]
  change ∑ i : Fin 3, homologyMap (Components.take S3 i) 3 ≫
    homologyMap (singular.map (Components.incl S3 i)) 3 =
    𝟙 ((singular.obj (Components.space 3 S3)).homology 3) at e
  rw [← e,sum_comp]
  have f (j : Fin 3) : homologyMap (singular.map (Components.incl S3 j)) 3 ≫ jointMap ≫ run i =
      if j = i then 𝟙 _ else 0 := by rw [← assoc,k,pick]
  rw [Finset.sum_eq_single i]
  · rw [assoc,f,ite_eq_left rfl,Category.comp_id]
  · intro j _ h
    rw [assoc,f,ite_eq_right h,comp_zero]
  · simp
lemma inner_mono : Mono jointMap := by
  apply (ModuleCat.mono_iff_injective _).mpr
  intro x y e
  have he (i : Fin 3) : homologyMap (Components.take S3 i) 3 x =
      homologyMap (Components.take S3 i) 3 y := by
    rw [← read_component]
    exact congrArg (run i).hom e
  have eq := Components.homol_reassemble 3 S3 3
  have h := congr_hom eq x
  have h' := congr_hom eq y
  let q := fun i : Fin 3 => homologyMap (Components.take S3 i) 3 ≫
    homologyMap (singular.map (Components.incl S3 i)) 3
  change (∑ i, q i).hom x = x at h
  change (∑ i, q i).hom y = y at h'
  rw [ModuleCat.hom_sum,LinearMap.sum_apply] at h h'
  refine h.symm.trans (Eq.trans ?_ h')
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (homologyMap (singular.map (Components.incl S3 i)) 3).hom (he i)
end
section
open CapHomology Chiral.Orient Chiral.Relative
export Chiral.Relative (pushAt pushAt_comp)
def combine : (Fin 3 → H3 S3) →ₗ[ℚ] H3 Shell :=
  ∑ i, (pushAt 3 (inner i)).comp (LinearMap.proj i)
lemma combine_apply (x : Fin 3 → H3 S3) : combine x = ∑ i, pushAt 3 (inner i) (x i) := by
  rw [combine,LinearMap.sum_apply]
  rfl
lemma recover (x : Fin 3 → H3 S3) (i : Fin 3) : (run i).hom (combine x) = x i := by
  rw [combine_apply,map_sum,Finset.sum_eq_single i]
  · exact (congr_hom ((pick i i).trans (ite_eq_left rfl)) (x i))
  · intro j _ h
    exact congr_hom ((pick i j).trans (ite_eq_right h)) (x j)
  · simp
lemma combine_onto : Surjective combine := by
  have hi : Injective combine := fun x y h => funext fun i =>
    (recover x i).symm.trans ((congrArg (run i).hom h).trans (recover y i))
  have s := A2.shell_bound A2.affine_three
  have := s.finite
  have := sphere_three.finite
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mp hi
  refine le_antisymm (LinearMap.finrank_le_finrank_of_injective hi) ?_
  rw [Module.finrank_pi_fintype]
  simp only [Fin.sum_univ_three]
  exact s.rank
lemma resolution (x : H3 Shell) : x = ∑ i, pushAt 3 (inner i) ((run i).hom x) := by
  obtain ⟨y,rfl⟩ := combine_onto x
  simp only [recover]
  exact combine_apply y
end
end FreePlug.Detect
namespace Chiral.Orient
section
open CapHomology LensTower Relative
open CapHomology.RealHandle
lemma first_iso (B C : Chain) (z : IsZero (C.homology 3)) :
    IsIso (homologyMap (biprod.inl : B ⟶ B ⊞ C) 3) := by
  refine ⟨homologyMap biprod.fst 3,?_,?_⟩
  · rw [← homologyMap_comp,biprod.inl_fst,homologyMap_id]
  · have h := congrArg (fun f : B ⊞ C ⟶ B ⊞ C => homologyMap f 3) biprod.total
    have e : homologyMap (biprod.inr : C ⟶ B ⊞ C) 3 = 0 := z.eq_of_src _ _
    rw [homologyMap_add,homologyMap_comp,homologyMap_comp,e,comp_zero,add_zero,
      homologyMap_id] at h
    exact h
lemma pushout_first {A B C : Chain} (i : A ⟶ B) (j : A ⟶ C) [Mono i]
    (z₂ : IsZero (A.homology 2)) (z₃ : IsZero (A.homology 3)) (z : IsZero (C.homology 3)) :
    IsIso (homologyMap (pushout.inl i j) 3) := by
  let G := biprod.desc (pushout.inl i j) (pushout.inr i j)
  have s := glueExact i j
  have : Mono (homologyMap G 3) := (s.homology_exact₂ 3).mono_g (z₃.eq_of_src _ _)
  have : Epi (homologyMap G 3) := (s.homology_exact₃ 3 2 rfl).epi_f (z₂.eq_of_tgt _ _)
  have := isIso_of_mono_of_epi (homologyMap G 3)
  have := first_iso B C z
  have h : (biprod.inl : B ⟶ B ⊞ C) ≫ G = pushout.inl i j := biprod.inl_desc _ _
  rw [← h,homologyMap_comp]
  infer_instance
variable {W : Type} [TopologicalSpace W] (A : Adjunction W L9 1)
lemma open_side_iso : IsIso (homologyMap (singular.map (OpenCover.into A.U)) 3) := by
  let i := singular.map (OpenCover.left A.U A.V)
  let j := singular.map (OpenCover.right A.U A.V)
  have := A.contractV
  have := pushout_first i j ((circle_high 1 one_ne_zero).of_iso (homologyIso A.oneOverlap 2))
    ((circle_high 2 (by decide)).of_iso (homologyIso A.oneOverlap 3))
    (contractibleHomol Q A.V 3 (by decide))
  have := OpenCover.quasi_cmp A.U A.V A.openU A.openV A.union
  have : IsIso (homologyMap (OpenCover.comparison A.U A.V) 3) :=
    (isoOfQuasiIsoAt _ 3).isIso_hom
  have h : pushout.inl i j ≫ OpenCover.comparison A.U A.V = singular.map (OpenCover.into A.U) :=
    pushout.inl_desc _ _ _
  rw [← h,homologyMap_comp]
  infer_instance
lemma incoming_iso : IsIso (homologyMap (inc A.incoming) 3) := by
  have : IsIso (homologyMap (inc A.spine) 3) := (homologyIso A.ontoEnd 3).isIso_inv
  have := open_side_iso A
  change IsIso (homologyMap (singular.map (ofHom A.spine ≫ OpenCover.into A.U)) 3)
  rw [singular.map_comp,homologyMap_comp]
  infer_instance
end
section
open CapHomology Pinch Relative DoubleCyl GlueCover
variable {L W A : Type} [TopologicalSpace L] [TopologicalSpace W] [TopologicalSpace A]
  (f : Fin 2 → C(L,W)) (g : C(L,A))
abbrev Joined := D (both f) (two g)
abbrev body := traceI (both f) (two g)
abbrev patch (i : Fin 2) := capI (both f) (two g) i
def bridge (i : Fin 2) : C(L × I, Joined f g) :=
  ⟨fun p => mid (both f) (two g) ((i,p.1),p.2),
    (mid_cont _ _).comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)⟩
lemma bridge_start (i : Fin 2) :
    (bridge f g i).comp (slice L 0) = (body f g).comp (f i) :=
  map_ext fun x => mid_zero (both f) (two g) (i,x)
lemma bridge_end (i : Fin 2) :
    (bridge f g i).comp (slice L 1) = (patch f g i).comp g :=
  map_ext fun x => mid_one (both f) (two g) (i,x)
def attached (i : Fin 2) (z : Cn L 3) (a : Cn A 4) : Cn (Joined f g) 4 :=
  send (patch f g i) a + send (bridge f g i) (collar z)
lemma bd_attached (i : Fin 2) (z : Cn L 3) (hz : bd z = 0)
    (a : Cn A 4) (ha : bd a = send g z) :
    bd (attached f g i z a) = send (body f g) (send (f i) z) := by
  rw [attached,bd_add,bd_send,ha,bd_send,bd_collar z hz,send_sub,
    send_comp,send_comp,send_comp,bridge_start,bridge_end,send_comp]
  abel
def radial : C(L × I, Cone g) :=
  ⟨fun p => mid (pt L) g (p.1,delay p.2),
    (mid_cont _ _).comp (continuous_fst.prodMk (delay.continuous.comp continuous_snd))⟩
lemma radial_start : (radial g).comp (slice L 0) = constMap L (vertex g) := by
  apply map_ext
  intro x
  change mid (pt L) g (x,delay 0) = vertex g
  rw [delay_zero,mid_zero]; rfl
lemma radial_end : (radial g).comp (slice L 1) = (includeCap g).comp g := by
  apply map_ext
  intro x
  change mid (pt L) g (x,delay 1) = _
  rw [delay_one,mid_one]; rfl
def sector (z : Cn L 3) (a : Cn A 4) : Cn (Cone g) 4 :=
  send (includeCap g) a + send (radial g) (collar z) -
    (send (constMap A (vertex g)) a +
      send (constMap (L × I) (vertex g)) (collar z))
lemma bd_sector (z : Cn L 3) (hz : bd z = 0) (a : Cn A 4) (ha : bd a = send g z) :
    bd (sector g z a) = 0 := by
  simp only [sector,bd_sub,bd_add,bd_send,ha,bd_collar z hz,send_sub,send_comp,radial_start,radial_end]
  change _ + (send (constMap L (vertex g)) z - _) -
    (send (constMap L (vertex g)) z +
      (send (constMap L (vertex g)) z - send (constMap L (vertex g)) z)) = 0
  abel
def closedSector (z : Cn L 3) (hz : bd z = 0) (a : Cn A 4) (ha : bd a = send g z) :
    H4 (Cone g) := class4 (sector g z a) (bd_sector g z hz a ha)
lemma projected (i j : Fin 2) (z : Cn L 3) (a : Cn A 4) :
    send (pinch (both f) g i) (attached f g j z a) =
      (if j = i then sector g z a else 0) +
      send (constMap (Joined f g) (vertex g)) (attached f g j z a) := by
  have h₁ : (pinch (both f) g i).comp (patch f g j) =
      if j = i then includeCap g else constMap A (vertex g) := by
    apply map_ext
    intro x
    rw [ContinuousMap.comp_apply]
    erw [pinch_right]
  have h₂ : (pinch (both f) g i).comp (bridge f g j) =
      if j = i then radial g else constMap (L × I) (vertex g) := by
    apply map_ext
    intro x
    rw [ContinuousMap.comp_apply]
    erw [pinch_mid]
    split <;> rfl
  simp only [attached,send_add,send_comp,h₁,h₂,sector,ContinuousMap.const_comp]
  split <;> abel
def assembled (z : Cn L 3) (a : Cn A 4) (w : Cn W 4) : Cn (Joined f g) 4 :=
  attached f g 0 z a + attached f g 1 z a - send (body f g) w
lemma assembled_pinch (z : Cn L 3) (a : Cn A 4) (w : Cn W 4) (i : Fin 2) :
    send (pinch (both f) g i) (assembled f g z a w) =
      sector g z a + send (constMap (Joined f g) (vertex g)) (assembled f g z a w) := by
  have hb : send (pinch (both f) g i) (send (body f g) w) =
      send (constMap (Joined f g) (vertex g)) (send (body f g) w) := by
    rw [send_comp,send_comp]
    rfl
  simp only [assembled,send_sub,send_add,hb,projected]
  fin_cases i <;> simp <;> abel
lemma assembled_cycle (z : Cn L 3) (hz : bd z = 0) (a : Cn A 4) (ha : bd a = send g z)
    (w : Cn W 4) (hw : bd w = endSum f z) :
    bd (assembled f g z a w) = 0 := by
  rw [assembled,bd_sub,bd_add,bd_attached f g 0 z hz a ha,bd_attached f g 1 z hz a ha,
    bd_send,hw,endSum,send_add,sub_self]
lemma glued (z : Cn L 3) (hz : bd z = 0) (a : Cn A 4) (ha : bd a = send g z)
    (h : Opposite f z hz) :
    ∃ u : H4 (Joined f g), ∀ i, push4 (pinch (both f) g i) u = closedSector g z hz a ha := by
  obtain ⟨w,hw⟩ := (trace_chain_iff f z hz).mpr h
  let t := assembled f g z a w
  have ht : t ≫ (chainOf (Joined f g)).d 4 3 = 0 :=
    assembled_cycle f g z hz a ha w hw
  refine ⟨class4 t ht,fun i => ?_⟩
  let k := constMap (Joined f g) (vertex g)
  have e : t ≫ (inc (pinch (both f) g i)).f 4 = sector g z a + t ≫ (inc k).f 4 :=
    assembled_pinch f g z a w i
  have h₁ := bd_sector g z hz a ha
  have h₂ := push_cycle t ht k
  have zero : class4 (t ≫ (inc k).f 4) h₂ = 0 :=
    (push4_class4 t ht k).symm.trans (push4_const _ _)
  have he : class4 (t ≫ (inc (pinch (both f) g i)).f 4) (push_cycle t ht _) =
      class4 (sector g z a + t ≫ (inc k).f 4) (add_cycle _ h₁ _ h₂) := by
    congr 1
  rw [push4_class4,he,class4_add _ h₁ _ h₂,zero,add_zero]
  rfl
end
end Chiral.Orient
namespace Chiral.LocalForm
open Pinch Relative FreePlug LensTower Cap
open CapHomology hiding Deck
open LensTower.Cyclic Calibration
lemma expand_two {X : Type} [TopologicalSpace X] (u : H4 X) (f g : Dual X) (x y : ℚ) :
    sqr u (x • f + y • g) =
    sqr u f * x^2 + (sqr u (f+g) - sqr u f - sqr u g) * x * y + sqr u g * y^2 := by
  simp only [sqr,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,smul_eq_mul]
  ring
end Chiral.LocalForm
namespace Chiral.Pinch
open DoubleCyl FreePlug LensTower
open CapHomology Calibration Relative
lemma seams_vanish : EndVanishing (chainOf Seams) := by
  exact ⟨seamH1,CapCover.copies 3 2 Mesh.sphere.h₂⟩
def shellIso : H2 Shell ≃ₗ[ℚ] H2 ShellCone :=
  (includeCapIso (seams inner) seams_vanish).trans (includeCapIso shellOuter Mesh.lens_three)
end Chiral.Pinch
namespace Chiral.Orient
section
open CapHomology LensTower
open CapHomology.RealHandle
variable (M : Dual.Pair) {Y : Type} [TopologicalSpace Y]
lemma collapse_block (p : C(M.X,Y)) (v : Y) (hv : ∀ z, p (M.j z) = v) :
    ∃ k : C(M.W,Y), (∀ x t, k (M.common.p (x,t)) = p x) ∧ (∀ z, k (M.common.h z) = v) := by
  let g : C((M.X × I) ⊕ Dual.Forward.Params,M.W) :=
    ⟨_,M.common.p.continuous.sumElim M.common.h.continuous⟩
  have hg : IsQuotientMap g := by
    apply g.continuous.isClosedMap.isQuotientMap g.continuous
    intro w
    rcases M.common.cover w with ⟨x,rfl⟩|⟨z,rfl⟩
    · exact ⟨.inl x,rfl⟩
    · exact ⟨.inr z,rfl⟩
  let l : C((M.X × I) ⊕ Dual.Forward.Params,Y) :=
    ⟨_,(p.continuous.comp continuous_fst).sumElim (continuous_const (y := v))⟩
  have hl : FactorsThrough l g := by
    rintro (⟨x,t⟩|⟨s,u,a,b⟩) (⟨y,r⟩|⟨w,z,c,d⟩) e
    · exact congrArg (fun q : M.X × I => p q.1) (M.common.inj e)
    · exact (congrArg p ((M.common.seam x t w z c d).mp e).1).trans (hv _)
    · exact ((congrArg p ((M.common.seam y r s u a b).mp e.symm).1).trans (hv _)).symm
    · rfl
  exact ⟨hg.lift l hl,fun x t => lift_apply hg l hl (.inl (x,t)),
    fun z => lift_apply hg l hl (.inr z)⟩
lemma extend_trace (f g : C(L9,Y)) (v : Y)
    (hf : ∀ z, f (M.F.a z) = v) (hg : ∀ z, g (M.G.a z) = v)
    (he : ∀ x, f (M.F.i x) = g (M.G.i x)) :
    ∃ k : C(M.W,Y), k.comp M.first.incoming = f ∧ k.comp M.second.incoming = g := by
  have hv : ∀ z, (f.comp M.F.i) (M.j z) = v := by
    rintro ⟨s,t⟩
    change f (M.F.i _) = _
    rw [(M.F.seam _ s t 1).mpr ⟨rfl,rfl⟩,hf]
  obtain ⟨k,hp,hc⟩ := collapse_block M _ v hv
  refine ⟨k,map_ext fun x => ?_,map_ext fun x => ?_⟩
  · change k (M.first.collar (x,0)) = f x
    rcases M.F.cover x with ⟨y,rfl⟩|⟨z,rfl⟩
    · exact hp y 0
    · obtain ⟨s,t,a,rfl⟩ := Dual.Forward.faceOnto Dual.standard z
      rw [hf,← Dual.Forward.block_hi M.F M.first rfl]
      exact hc _
  · change k (M.second.collar (x,0)) = g x
    rcases M.G.cover x with ⟨y,rfl⟩|⟨z,rfl⟩
    · rw [M.exterior_paths]
      exact (hp y _).trans (he y)
    · obtain ⟨s,t,a,rfl⟩ := Dual.Forward.faceOnto Dual.standard z
      rw [hg,Dual.Pair.second,Dual.Backward.collar_torus]
      exact hc _
end
section
open Filter Set SphereBand LensTower ChiralBand
def compress (r : ℝ) (p : I × Space) : Space :=
  OnePoint.map (fun x : E3 => (1 - (p.1 : ℝ) * max 0 (min 1 (r + 1 - ‖x‖))) • x) p.2
lemma cont_compress (r : ℝ) : Continuous (compress r) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t,x⟩
  induction x using OnePoint.rec with
  | coe x =>
    rw [ContinuousAt,nhds_prod_eq,OnePoint.nhds_coe_eq,prod_map_right,tendsto_map'_iff,
      ← nhds_prod_eq]
    have h : Continuous (fun q : I × E3 =>
        (1 - (q.1 : ℝ) * max 0 (min 1 (r + 1 - ‖q.2‖))) • q.2) := by fun_prop
    exact (OnePoint.continuous_coe.comp h).continuousAt
  | infty =>
    let K := Metric.closedBall (0 : E3) (r+1)
    have hK : IsCompact K := isCompact_closedBall _ _
    have hU := OnePoint.hasBasis_nhds_infty.mem_of_mem (i := K) ⟨hK.isClosed,hK⟩
    apply continuousAt_snd.congr
    filter_upwards [continuousAt_snd.preimage_mem_nhds hU]
    rintro ⟨u,y⟩ hy
    change y ∈ (↑) '' Kᶜ ∪ {(OnePoint.infty : Space)} at hy
    rcases hy with ⟨z,hz,rfl⟩ | (rfl : y = _)
    · have hb : r + 1 - ‖z‖ ≤ 0 := by
        have hh : r + 1 < ‖z‖ := by simpa [K,Metric.mem_closedBall] using hz
        exact sub_nonpos.mpr hh.le
      simp [compress,max_eq_left ((min_le_right _ _).trans hb)]
    · rfl
lemma shrink {K : Set E3} (hc : IsCompact K) :
    ∃ c : C(Space,Space), c.Homotopic (idMap Space) ∧
      ∀ x ∈ ((↑) : E3 → Space) '' K, c x = (↑(0 : E3) : Space) := by
  obtain ⟨r,hr⟩ := hc.isBounded.exists_norm_le
  let c : C(Space,Space) :=
    ⟨fun y => compress r (1,y),(cont_compress r).comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨c,Homotopic.symm ⟨⟨⟨compress r,cont_compress r⟩,?_,fun _ => rfl⟩⟩,?_⟩
  · intro x
    change compress r (0,x) = x
    induction x using OnePoint.rec with
    | coe x => simp [compress]
    | infty => rfl
  · rintro _ ⟨x,hx,rfl⟩
    have h : (1 : ℝ) ≤ r + 1 - ‖x‖ := by linarith [hr x hx]
    simp [c,compress,min_eq_left h]
lemma trace_extension (R : SmoothData) :
    ∃ k : C(R.surgery.W,Space),
      (k.comp R.surgery.first.incoming).Homotopic R.left ∧
      (k.comp R.surgery.second.incoming).Homotopic R.right := by
  obtain ⟨c,hc,hv⟩ := shrink R.cptRegion
  have hl (z) : c (R.left (R.surgery.F.a z)) = (↑(0 : E3) : Space) :=
    hv _ (R.tangles.F.a z).property
  have hr (z) : c (R.right (R.surgery.G.a z)) = (↑(0 : E3) : Space) :=
    hv _ (R.tangles.G.a z).property
  obtain ⟨k,h₁,h₂⟩ := extend_trace R.surgery (c.comp R.left) (c.comp R.right) _ hl hr
    (fun x => congrArg c (R.tangles.dual_agrees x))
  refine ⟨k,?_,?_⟩
  · rw [h₁]
    exact hc.comp (Homotopic.refl R.left)
  · rw [h₂]
    exact hc.comp (Homotopic.refl R.right)
end
section
open SphereBand LensTower LensBranch TorusChart Relative Cap LocalForm
open CapHomology hiding Deck
def projection : C(L9,Space) := ⟨baseProjection,cont_transport _⟩
def reflection : C(Space,Space) := ⟨reflectSpace,reflectSpace.continuous⟩
lemma end_maps (R : SmoothData) :
    R.left.Homotopic projection ∧ R.right.Homotopic (reflection.comp projection) := by
  refine ⟨(R.f_id.comp (Homotopic.refl projection)).symm,?_⟩
  let g : C(Space,Space) := ⟨R.g,R.g.continuous⟩
  have e : g.comp R.right = reflection.comp projection :=
    map_ext fun x => R.g.apply_symm_apply (reflectSpace (baseProjection x))
  rw [← e]
  exact R.g_id.comp (Homotopic.refl R.right)
lemma maps_homotopic {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X,Y)}
    (h : f.Homotopic g) :
    homologyMap (inc f) 3 = homologyMap (inc g) 3 := by
  obtain ⟨H⟩ := h
  have K : TopCat.Homotopy (ofHom f) (ofHom g) := H
  exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor K Q 3
lemma trace_evaluation (R : SmoothData) :
    ∃ k : C(R.surgery.W,Space),
      homologyMap (inc R.surgery.first.incoming) 3 ≫ homologyMap (inc k) 3 =
        homologyMap (inc projection) 3 ∧
      homologyMap (inc R.surgery.second.incoming) 3 ≫ homologyMap (inc k) 3 =
        homologyMap (inc projection) 3 ≫ homologyMap (inc reflection) 3 := by
  obtain ⟨k,hf,hg⟩ := trace_extension R
  obtain ⟨a,b⟩ := end_maps R
  refine ⟨k,?_,?_⟩
  · rw [inc_comp]
    exact maps_homotopic (hf.trans a)
  · rw [inc_comp,inc_comp]
    exact maps_homotopic (hg.trans b)
lemma trace_opposition (R : SmoothData)
    (hπ : Mono (homologyMap (inc projection) 3))
    (hρ : homologyMap (inc reflection) 3 = -𝟙 (H3 Space)) :
    homologyMap (inc R.surgery.first.incoming) 3 =
      -homologyMap (inc R.surgery.second.incoming) 3 := by
  obtain ⟨k,hf,hg⟩ := trace_evaluation R
  let u := homologyMap (inc R.surgery.first.incoming) 3
  let v := homologyMap (inc k) 3
  have : IsIso u := incoming_iso _
  have hv : Mono v := by
    have h : v = inv u ≫ homologyMap (inc projection) 3 := by
      rw [← hf]
      exact (IsIso.inv_hom_id_assoc u v).symm
    rw [h]
    infer_instance
  rw [← cancel_mono v,neg_comp]
  unfold v
  rw [hf,hg,hρ,comp_neg,Category.comp_id,neg_neg]
lemma opposite_of_degrees (R : SmoothData)
    (hπ : Mono (homologyMap (inc projection) 3))
    (hρ : homologyMap (inc reflection) 3 = -𝟙 (H3 Space))
    (z : Cn L9 3) (hz : bd z = 0) : Opposite (bottom R.surgery.trace) z hz := by
  change seamClass z hz ≫ homologyMap (inc R.surgery.first.incoming) 3 =
    -(seamClass z hz ≫ homologyMap (inc R.surgery.second.incoming) 3)
  rw [trace_opposition R hπ hρ,comp_neg]
end
section
open CapHomology Relative
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
lemma sum_push (U T : Set X) (hU : IsOpen U) (hT : IsOpen T) (cov : U ∪ T = Set.univ)
    (f g h k : C(X,Y))
    (a : ∀ x ∈ U, f x = h x ∧ g x = k x)
    (b : ∀ x ∈ T, f x = k x ∧ g x = h x) :
    homologyMap (inc f) 3 + homologyMap (inc g) 3 =
      homologyMap (inc h) 3 + homologyMap (inc k) 3 := by
  have e (S : Set X) (p q : C(X,Y)) (he : ∀ x ∈ S, p x = q x) :
      singular.map (OpenCover.into S) ≫ inc p = singular.map (OpenCover.into S) ≫ inc q := by
    unfold inc
    rw [← singular.map_comp,← singular.map_comp]
    apply congrArg singular.map
    ext x
    exact he x.val x.property
  have r : OpenCover.comparison U T ≫ (inc f + inc g) =
      OpenCover.comparison U T ≫ (inc h + inc k) := by
    unfold OpenCover.comparison
    apply pushout.hom_ext
    · rw [← assoc,← assoc,pushout.inl_desc,comp_add,
        comp_add,e U f h (fun x hx => (a x hx).1),e U g k (fun x hx => (a x hx).2)]
    · rw [← assoc,← assoc,pushout.inr_desc,comp_add,
        comp_add,e T f k (fun x hx => (b x hx).1),e T g h (fun x hx => (b x hx).2),
        add_comm]
  have := OpenCover.epi_all U T hU hT cov 3
  rw [← homologyMap_add,← homologyMap_add,← cancel_epi (homologyMap (OpenCover.comparison U T) 3),
    ← homologyMap_comp,← homologyMap_comp,r]
end
end Chiral.Orient
