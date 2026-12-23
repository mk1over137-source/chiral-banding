-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.OrientReflection

@[expose] public section

/-! All eighteen transformations over the regular locus are homotopic
to the identity. In the conjugated second coordinate, exchange is the
ordinary swap, obtained by rotating the difference coordinate. -/
noncomputable section
namespace Chiral.Branch
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open SphereBand LensTower Relative Orient
open CapHomology hiding Deck
open Topology Set
open LensBranch Metric
open scoped ComplexConjugate unitInterval

def mix (u : Circle) (x : LensTower.V) : LensTower.V :=
  pair ((left x + right x + (u : ℂ) * (left x - right x)) / 2)
    ((left x + right x - (u : ℂ) * (left x - right x)) / 2)

theorem mix_norm (u : Circle) (x : LensTower.V) : ‖mix u x‖ = ‖x‖ := by
  have n (y : LensTower.V) :
      ‖left y + right y‖^2 + ‖left y - right y‖^2 = 2 * ‖y‖^2 := by
    rw [parallelogram_law_with_norm ℂ]
    simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,left,right]
  have h := n (mix u x)
  have a : left (mix u x) + right (mix u x) = left x + right x := by
    rw [mix,left_pair,right_pair]
    ring
  have b : left (mix u x) - right (mix u x) = (u : ℂ) * (left x - right x) := by
    rw [mix,left_pair,right_pair]
    ring
  rw [a,b,norm_mul,Circle.norm_coe,one_mul,n] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

def exchangeMap : C(S3,S3) := ⟨exchange,continuous_exchange⟩

theorem exchange_path : (ContinuousMap.id S3).Homotopic exchangeMap := by
  let p := PathConnectedSpace.somePath (1 : Circle) (-1)
  let m (z : I × S3) := mix (p z.1) z.2.val
  have hm : Continuous m := by
    unfold m mix LensBranch.pair left right
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  have hs (z : I × S3) : m z ∈ sphere (0 : LensTower.V) 1 :=
    mem_sphere_zero_iff_norm.mpr ((mix_norm _ _).trans (mem_sphere_zero_iff_norm.mp z.2.property))
  refine ⟨⟨⟨fun z => ⟨m z,hs z⟩,hm.subtype_mk _⟩,?_,?_⟩⟩
  · intro x
    apply Subtype.ext
    change mix (p 0) x.val = x.val
    apply coord_ext <;> simp [mix]
  · intro x
    apply Subtype.ext
    change mix (p 1) x.val = swap x.val
    apply coord_ext <;> simp [mix] <;> ring

def rotate (g : G) : C(S3,S3) := ⟨fun x => g • x,continuous_const_smul g⟩

theorem rotate_path (g : G) : (ContinuousMap.id S3).Homotopic (rotate g) := by
  let u : Circle := ⟨(g.val : ℂ),mem_sphere_zero_iff_norm.mpr
    (Complex.norm_eq_one_of_mem_rootsOfUnity g.prop)⟩
  let p := PathConnectedSpace.somePath (1 : Circle) u
  let m (z : I × S3) := (p z.1 : ℂ) • z.2.val
  have hm : Continuous m :=
    (continuous_subtypeVal.comp (p.continuous.comp continuous_fst)).smul
      (continuous_subtypeVal.comp continuous_snd)
  have hs (z : I × S3) : m z ∈ sphere (0 : LensTower.V) 1 := by
    unfold m
    rw [mem_sphere_zero_iff_norm,norm_smul,Circle.norm_coe,one_mul]
    exact mem_sphere_zero_iff_norm.mp z.2.property
  refine ⟨⟨⟨fun z => ⟨m z,hs z⟩,hm.subtype_mk _⟩,?_,?_⟩⟩
  · intro x
    apply Subtype.ext
    change (p 0 : ℂ) • x.val = x.val
    simp
  · intro x
    apply Subtype.ext
    change (p 1 : ℂ) • x.val = (g.val : ℂ) • x.val
    rw [p.target]

abbrev Index := Bool × G

def move (i : Index) := (rotate i.2).comp (if i.1 then exchangeMap else ContinuousMap.id S3)

theorem move_path (i : Index) : (ContinuousMap.id S3).Homotopic (move i) := by
  rcases i with ⟨b,g⟩
  cases b
  · exact rotate_path g
  · exact (rotate_path g).comp exchange_path

end Chiral.Branch
