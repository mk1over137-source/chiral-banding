-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.FreePlugShellRank

@[expose] public section

/-! A weighted cone over the affine smoothing. Two elementary shears
move the zero face into the positive region without changing z³. -/
noncomputable section
namespace FreePlug
open Topology Metric LensTower
open scoped ComplexConjugate
open scoped unitInterval
namespace A2
open Filter

open CategoryTheory HomologicalComplex CapHomology

theorem dominated {B D : Type} [TopologicalSpace B] [TopologicalSpace D]
    (f : C(B,D)) (g : C(D,B)) (h : (g.comp f).Homotopic (ContinuousMap.id B))
    (a : rankAt D 2 2) : rankAt B 2 2 := by
  have ep := epi_of_epi_fac (homology_comp f g h 2)
  exact a.quotient (homologyMap (singular.map (TopCat.ofHom g)) 2)

abbrev Cone := {p : LensTower.V × ℝ × ℂ // p.1 ≠ 0 ∧ 0 ≤ p.2.1 ∧
  p.2.2^3 = (p.2.1 : ℂ) + p.1 0 * p.1 1}
abbrev Tall := {p : Cone // 0 < p.val.2.1}

def shiftV (s : I) (x : Cone) := x.val.1 1 - (s.val : ℂ) * conj (x.val.1 0)
def shiftU (s : I) (x : Cone) := x.val.1 0 - (s.val : ℂ) * conj (shiftV s x)
def increment (s : I) (x : Cone) :=
  x.val.2.1 + s.val * (‖x.val.1 0‖ ^ 2 + ‖shiftV s x‖ ^ 2)

theorem shiftEq (s : I) (x : Cone) :
    x.val.2.2 ^ 3 = (increment s x : ℂ) + shiftU s x * shiftV s x := by
  rw [x.prop.2.2,increment,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_add,
    ← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,
    ← Complex.mul_conj,shiftU,shiftV]
  ring

theorem shiftNe (s : I) (x : Cone) (a : x.val.1 0 = 0) (b : shiftV s x = 0) : False :=
  x.prop.1 (veq a (by simpa [shiftV,a] using b))

def shear (s : I) (x : Cone) : Cone :=
  ⟨(!₂[shiftU s x,shiftV s x],increment s x,x.val.2.2),by
    intro e
    have a : shiftU s x = 0 := congrArg (fun v : LensTower.V => v 0) e
    have b : shiftV s x = 0 := congrArg (fun v : LensTower.V => v 1) e
    exact shiftNe s x (by simpa [shiftU,b] using a) b,
    add_nonneg x.prop.2.1 (mul_nonneg s.prop.1 (by positivity)),shiftEq s x⟩

theorem shear_pos (x : Cone) : 0 < increment 1 x := by
  apply add_pos_of_nonneg_of_pos x.prop.2.1
  apply mul_pos (by exact zero_lt_one)
  by_cases e : x.val.1 0 = 0
  · have := (show shiftV 1 x ≠ 0 from shiftNe 1 x e)
    positivity
  · positivity

theorem shear_cont : Continuous (fun x : I × Cone => shear x.1 x.2) := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun x : I × Cone => shiftU x.1 x.2)
      unfold shiftU shiftV
      fun_prop
    · change Continuous (fun x : I × Cone => shiftV x.1 x.2)
      unfold shiftV
      fun_prop
  · unfold increment shiftV
    fun_prop

theorem shear_zero (x : Cone) : shear 0 x = x := by
  apply Subtype.ext
  refine Prod.ext (veq ?_ ?_) (Prod.ext ?_ rfl)
  · change shiftU 0 x = _
    simp [shiftU]
  · change shiftV 0 x = _
    simp [shiftV]
  · change increment 0 x = _
    simp [increment]

theorem coneBoundOfTall (h : rankAt Tall 2 2) : rankAt Cone 2 2 := by
  let f : C(Cone,Tall) := ⟨fun x => ⟨shear 1 x,shear_pos x⟩, Continuous.subtype_mk
    (shear_cont.comp (continuous_const.prodMk continuous_id)) _⟩
  let g : C(Tall,Cone) := ⟨Subtype.val,continuous_subtypeVal⟩
  refine dominated f g (ContinuousMap.Homotopic.symm ⟨?_⟩) h
  exact { toFun := fun x => shear x.1 x.2
          continuous_toFun := shear_cont
          map_zero_left := shear_zero
          map_one_left := fun _ => rfl }

end A2
end FreePlug
