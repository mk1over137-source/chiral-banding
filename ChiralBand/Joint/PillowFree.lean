-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PillowGraph

@[expose] public section

/-!
# Free edges in the first chart

Inward compression of the sides of the band puts each free edge at a
variable distance from the central plane. This file computes that distance
in the same signed coordinates as the two exchanged arcs.
-/
noncomputable section
namespace Pillow
open CapHomology (S1)
open CapHomology.RealHandle Topology
open scoped unitInterval ComplexConjugate

open Set Chiral SphereBand BandCharts ChiralBand

namespace Free

def onAxis (v : ℝ) (hv : |v| ≤ 1) : PlaneDisk := by
  refine ⟨⟨v,0⟩,mem_closedBall_zero_iff.mpr ?_⟩
  have h : ‖(⟨v,0⟩ : ℂ)‖^2 = v^2 := by rw [sq]; simp
  nlinarith [(abs_le.mp hv).1,(abs_le.mp hv).2]

theorem choose_sign (v : ℝ) : ∃ b, |v| * (sign b).val = v := by
  rcases le_total 0 v with h|h
  · exact ⟨true,by simp [sign,abs_of_nonneg h]⟩
  · exact ⟨false,by simp [sign,abs_of_nonpos h]⟩

theorem cart_onAxis (v : ℝ) (hv : |v| ≤ 1) : plain (cart (onAxis v hv)) = (v,0) := by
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

theorem axis (w : PlaneDisk) (v : ℝ) :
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

theorem band_coord (p : Ball) : (chart R p).val ∈ includeSet R.J ↔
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

theorem compressed (t y : ℝ) (b : Bool) :
    along t = compress R.a ((bit b,y),0) ↔
      t = (sign b).val * (1 / (1+2*R.a*bulge y)) := by
  have hn := bulge_nn y
  have ha := R.ha
  have hd : 1+2*R.a*bulge y ≠ 0 := by positivity
  cases b <;> simp only [along,compress,bit,sign,Bool.false_eq_true,ite_false,ite_true] <;>
    constructor <;> intro h <;> field_simp [hd] at h ⊢ <;> linarith

theorem trans_inside (v : ℝ) :
    Stretch.trans R.a c v ∈ Icc (0:ℝ) 1 ↔ |v| ≤ c := by
  have h := Stretch.trans_mono R.ha c_pos c_lt
  rw [mem_Icc,abs_le]
  exact and_congr
    ((show 0 ≤ Stretch.trans R.a c v ↔ Stretch.trans R.a c (-c) ≤ Stretch.trans R.a c v
      by rw [Stretch.trans_lo c_pos]).trans h.le_iff_le)
    ((show Stretch.trans R.a c v ≤ 1 ↔ Stretch.trans R.a c v ≤ Stretch.trans R.a c c
      by rw [Stretch.trans_hi c_pos]).trans h.le_iff_le)

theorem free (p : Ball) : (chart R p).val ∈ includeSet R.J ↔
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
end Pillow
