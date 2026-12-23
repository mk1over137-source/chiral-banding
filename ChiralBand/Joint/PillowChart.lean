-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PillowCartesian
public import ChiralBand.Joint.PillowStretch
public import ChiralBand.Joint.ExactExterior

@[expose] public section

/-!
# The actual incoming tangle

Use the first product coordinate along an attaching edge. On the
transverse square stretch the real axis at the marked points so that
the branch positions become exactly zero and one. This identifies the
two product arcs and the whole exterior seam in the original band chart.
-/
noncomputable section
namespace Pillow
open CapHomology (S1)
open CapHomology.RealHandle Topology
open scoped unitInterval ComplexConjugate

open Set Chiral SphereBand BandCharts ChiralBand

def along (x : ℝ) := (1+x)/2
def height (a x : ℝ) := a*x

theorem along_mono : StrictMono along := by
  intro x y h
  unfold along
  linarith

theorem height_mono {a : ℝ} (ha : 0 < a) : StrictMono (height a) :=
  fun _ _ h => mul_lt_mul_of_pos_left h ha

theorem along_first : along (-1) = 0 := by norm_num [along]
theorem along_last : along 1 = 1 := by norm_num [along]
theorem height_first (a : ℝ) : height a (-1) = -a := by simp [height]
theorem height_last (a : ℝ) : height a 1 = a := by simp [height]

variable (R : SmoothData)

def coords (p : Ball) : A :=
  ((along p.1.val, Stretch.trans R.a c (cart p.2).1.val),height R.a (cart p.2).2.val)

theorem coords_mem (p : Ball) : coords R p ∈ box R.a :=
  ⟨⟨Stretch.within along_mono along_first along_last p.1,
    Stretch.within (Stretch.trans_mono R.ha c_pos c_lt) (Stretch.trans_first c_pos c_lt)
      (Stretch.trans_last c_pos c_lt) (cart p.2).1⟩,
    Stretch.within (height_mono R.ha) (height_first _) (height_last _) (cart p.2).2⟩

def packBox : C(Ball,↥(box R.a)) := by
  have := Stretch.trans_cont R.a c
  refine ⟨fun z => ⟨coords R z,coords_mem R z⟩,?_⟩
  unfold coords along height
  fun_prop

theorem pack_bij : Function.Bijective (packBox R) := by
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

theorem chart_apply (p : Ball) : (chart R p).val = (↑(R.e (coords R p)) : SphereBand.Space) := rfl

theorem cart_edge (w : PlaneDisk) :
    ‖w.val‖ = 1 ↔ |(cart w).1.val| = 1 ∨ |(cart w).2.val| = 1 := by
  rw [← cart_norm]
  obtain ⟨d,h⟩ := square.surjective (cart w)
  rw [← h]
  exact square_edge d

theorem chart_wall (p : Ball) : (chart R p).val ∈ R.exterior ↔ p ∈ wall := by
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

theorem bit_mem (b : Bool) : bit b ∈ ({0,1} : Set ℝ) := by cases b <;> simp [bit]

theorem bits (x : ℝ) (hx : x ∈ ({0,1} : Set ℝ)) : ∃ b, bit b = x := by
  rcases hx with (h|h)
  · exact ⟨false,h.symm⟩
  · exact ⟨true,(show x = 1 from h).symm⟩

theorem coords_line (b : Bool) (u : J) : coords R (line b u) = ((along u.val,bit b),0) := by
  have h := cart_foot b
  have h₁ : (cart (foot b)).1.val = c*(sign b).val := congrArg Prod.fst h
  have h₂ : (cart (foot b)).2.val = 0 := congrArg Prod.snd h
  change ((along u.val,Stretch.trans R.a c (cart (foot b)).1.val),
    R.a * (cart (foot b)).2.val) = _
  rw [h₁,h₂,mul_zero]
  cases b <;> simp [sign,bit,Stretch.trans_lo c_pos,Stretch.trans_hi c_pos]

theorem chart_line (b : Bool) (u : J) :
    (chart R (line b u)).val = (↑(R.b (along u.val,bit b)) : SphereBand.Space) := by
  let p := (along u.val,bit b)
  have hp : p ∈ attachingEdges :=
    ⟨Stretch.within along_mono along_first along_last u,bit_mem b⟩
  have he : (widen R.ha).symm (p,0) = (p,0) :=
    Prod.ext (Prod.ext (compress_edge R.a p hp) rfl) rfl
  rw [chart_apply,coords_line]
  exact congrArg (fun z : E3 => (↑z : SphereBand.Space))
    ((congrArg R.e he.symm).trans (R.model p (edge_subset hp)))

theorem chart_branch (p : Ball) : (chart R p).val ∈ includeSet R.K ↔ p ∈ branch := by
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

end Pillow
