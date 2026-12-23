-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.DetectStop

@[expose] public section

/-! Moving a neighbourhood of the outside arcs to the marked rim. -/
noncomputable section
namespace Chiral.SmoothData
open Set Topology SphereBand DetectBoundary BandCharts
open scoped unitInterval

theorem move_from_flow (R : SmoothData) (A : Set Space) (ha : IsOpen A)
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
    ((knot_compact R.smooth).image OnePoint.continuous_coe).inter_left R.closedExterior
  have ht : IsCompact T := by
    let i : ↥D → ↥A := Set.inclusion sub
    have eq : T = range i := Set.ext fun x =>
      ⟨fun hx => ⟨⟨x.val,hx⟩,rfl⟩,fun ⟨y,hy⟩ => hy ▸ (show i y ∈ T from y.prop)⟩
    let : CompactSpace ↥D := isCompact_iff_compactSpace.mp hk
    rw [eq]
    exact isCompact_range (continuous_inclusion sub)
  have safe (t : I) (hlt : t < 1) (z : ↥A) (hz : z ∈ T) : H (t,z) ∈ R.caps := by
    change z.val ∈ D at hz
    obtain ⟨hp,hq⟩ := (h z hz.2 (neq hz.1 _) (neq hz.1 _)).1 t hlt
    exact R.caps_knot _ ((reg t z).mpr hz.2) hp hq
  have land (z : ↥A) (hz : z ∈ T) : H (1,z) ∉ R.exterior := by
    change z.val ∈ D at hz
    rw [(h z hz.2 (neq hz.1 _) (neq hz.1 _)).2]
    exact R.mid_out _
  obtain ⟨d,O,ho,hT,hl,hs⟩ := stop R.closedExterior R.caps_open T ht H safe land
  let V : Set ↥R.exterior := Subtype.val ⁻¹' ((Subtype.val : A → Space) '' O)
  have hv : IsOpen V := (ha.isOpenMap_subtypeVal O ho).preimage continuous_subtypeVal
  have cover (w : R.exterior) : w ∈ R.regular ∨ w ∈ V := by
    by_cases hw : w.val ∈ includeSet R.K
    · let z : ↥A := ⟨w.val,sub ⟨w.prop,hw⟩⟩
      exact Or.inr ⟨z,hT ⟨w.prop,hw⟩,rfl⟩
    · exact Or.inl hw
  let a : C(↥V,↥A) := ⟨fun x => ⟨x.val.val,(image_subset_range _ _ x.prop).elim
    fun y hy => hy ▸ y.prop⟩,by fun_prop⟩
  have ao (x) : a x ∈ O := by
    obtain ⟨y,hy,he⟩ := x.prop
    exact (show y = a x from Subtype.ext he) ▸ hy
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
      change H (σ (1 : I) * d,a x) = x.val.val
      rw [unitInterval.symm_one,zero_mul,h0]
      rfl
    exact Subtype.ext ((R.push_fixed (f (1,x)) (he.symm ▸ x.val.prop)).trans he)
  · intro t x hx
    exact fun hn => hx ((reg _ _).mp ((R.push_knot (f (t,x))).mp hn))

end Chiral.SmoothData
