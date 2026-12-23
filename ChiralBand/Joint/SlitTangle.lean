-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.SlitLocal
public import ChiralBand.Joint.SlitGlue
public import ChiralBand.Joint.SlitFold
public import ChiralBand.Joint.BoxAssembly
public import ChiralBand.Joint.PillowSecond

@[expose] public section

/-! The slit argument only tests for a forbidden continuous section
near one point of each of the two arcs. Projection to the central disk
then supplies the slice input of the cylinder lemma. -/
noncomputable section
namespace Chiral.SmoothData
open SphereBand LensTower MatchBoundary Topology Set
open CapHomology (S1)
open scoped unitInterval

abbrev RegularBall := ↥(Pillow.branchᶜ : Set Pillow.Ball)

theorem twist {Y : Type} [TopologicalSpace Y] (A : Slit.Atlas RegularBall)
    (f : C(Y,Pillow.Ball)) (N : Bool → Set Pillow.Ball)
    (he : ∀ i, A.test i = Subtype.val ⁻¹' N i)
    (hn : ∀ i, ∀ s : C(↥(N i ∩ Pillow.branchᶜ),Y), (∀ z, f (s z) = z.val) → False) :
    Slit.Twists A (cut f Pillow.branchᶜ) := by
  intro i g hg
  let r : C(↥(N i ∩ Pillow.branchᶜ),↥(A.test i)) :=
    ⟨fun z ↦ ⟨⟨z.val,z.property.2⟩,by rw [he]; exact z.property.1⟩,
      by apply Continuous.subtype_mk; exact continuous_subtypeVal.subtype_mk _⟩
  let s : C(↥(N i ∩ Pillow.branchᶜ),Y) :=
    ⟨fun z ↦ (g (r z)).val,continuous_subtypeVal.comp (g.continuous.comp r.continuous)⟩
  exact hn i s (fun z ↦ congrArg Subtype.val (hg (r z)))

theorem footInterior (i : Bool) : (Pillow.middle,Pillow.foot i) ∉ Pillow.wall := by
  intro h
  rcases h with h|h
  · exact zero_ne_one ((abs_zero : |(0 : ℝ)| = 0).symm.trans h)
  · have hh := Pillow.cart_norm (Pillow.foot i)
    rw [Pillow.cart_foot,Prod.norm_def,Real.norm_eq_abs,abs_mul,Pillow.sign_abs,mul_one,
      norm_zero,abs_of_pos Pillow.c_pos,max_eq_left Pillow.c_pos.le] at hh
    exact Pillow.c_lt.ne (hh.trans h)

variable {R : SmoothData} {K : Set Space}

theorem MarkedBox.slice (B : MarkedBox R K) (p : C(L9,Space)) (hp : IsDouble K p)
    [LocallyPathConnectedSpace RegularBall] (A : Slit.Atlas RegularBall)
    (N : Bool → Set Pillow.Ball) (ho : ∀ i, IsOpen (N i))
    (hm : ∀ i, (Pillow.middle,Pillow.foot i) ∈ N i)
    (he : ∀ i, A.test i = Subtype.val ⁻¹' N i) : Pillow.Slice (B.q p) := by
  have hf := twist A Pillow.proj N he (fun i ↦ Pillow.noSection i (N i) (ho i) (hm i))
  have ht := twist A (B.q p) N he (fun i ↦ B.noSection p hp (ho i) (hm i)
    (by rw [Pillow.straight]; cases i <;> simp) (footInterior i))
  have two (y : RegularBall) : Nat.card (cut (B.q p) Pillow.branchᶜ ⁻¹' {y}) = 2 :=
    (Nat.card_congr (fibres _ _ _)).trans ((Nat.card_congr (B.fibreMap p y.val)).trans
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
    have e : r a = r b := E.injective (Subtype.ext h)
    have t := Pillow.axes.symm.injective (congrArg Subtype.val e)
    exact Subtype.ext (congrArg Prod.snd t)
  · intro z
    exact (congrArg Subtype.val (hE (r z))).trans (Pillow.proj_axes _ _ _)

def back (R : SmoothData) : R.MarkedBox (includeSet R.J) :=
  ⟨Pillow.chart2 R,Pillow.chart2_wall R,Pillow.chart2_branch R⟩

end Chiral.SmoothData
