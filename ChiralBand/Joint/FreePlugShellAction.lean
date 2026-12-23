-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.FreePlugShellHomology

@[expose] public section

/-! The deck transformations of the compact shell are homotopic to
the identity through rotations with reciprocal weights. In particular
the action on its rational singular homology is trivial. -/
noncomputable section
namespace FreePlug
open Topology Metric LensTower
open scoped ComplexConjugate
open scoped unitInterval

def spinPair (g : Circle) (x : S3) : S3 :=
  ⟨!₂[(g : ℂ)*x.val 0,conj (g : ℂ)*x.val 1],(Puncture.sphere_iff _).mpr (by
    change ‖(g : ℂ)*x.val 0‖ ^ 2 + ‖conj (g : ℂ)*x.val 1‖ ^ 2 = 1
    simp only [norm_mul, Complex.norm_conj,g.norm_coe,one_mul]
    exact (Puncture.sphere_iff _).mp x.prop)⟩

theorem spinPair_cont : Continuous (fun p : Circle × S3 => spinPair p.1 p.2) := by
  apply Continuous.subtype_mk
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun p : Circle × S3 => (p.1 : ℂ)*p.2.val 0)
    fun_prop
  · change Continuous (fun p : Circle × S3 => conj (p.1 : ℂ)*p.2.val 1)
    fun_prop

theorem spinPair_root (h : H) (x : S3) : spinPair (rootCircle h) x = twist h x := by
  refine s3_eq rfl ?_
  change conj (root h) * x.val 1 = root h ^ 2 * x.val 1
  rw [root_conj]

theorem rhs_spin (g : Circle) (x : S3) (t : I) : rhs (spinPair g x) t = rhs x t := by
  have e : (spinPair g x).val 0 * (spinPair g x).val 1 = x.val 0 * x.val 1 := by
    change (g : ℂ)*x.val 0 * (conj (g : ℂ)*x.val 1) = _
    rw [mul_mul_mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,g.norm_coe,one_pow,
      Complex.ofReal_one,one_mul]
  rw [rhs,rhs,e]

def spin (g : Circle) (p : Shell) : Shell :=
  ⟨(spinPair g p.val.1,p.val.2),p.prop.trans (rhs_spin _ _ _).symm⟩

theorem spin_cont : Continuous (fun p : Circle × Shell => spin p.1 p.2) :=
  Continuous.subtype_mk ((spinPair_cont.comp
    (continuous_fst.prodMk continuous_snd.subtypeVal.fst)).prodMk continuous_snd.subtypeVal.snd) _

theorem spin_root (h : H) (p : Shell) : spin (rootCircle h) p = h • p :=
  Subtype.ext (Prod.ext (spinPair_root _ _) rfl)

def deckMap (h : H) : C(Shell,Shell) := ⟨(h • ·),continuous_const_smul _⟩

theorem spin_homotopy (h : H) : (deckMap h).Homotopic (ContinuousMap.id Shell) := by
  let γ := PathConnectedSpace.somePath (rootCircle h) (rootCircle 1)
  refine ⟨{ toFun := fun x => spin (γ x.1) x.2
            continuous_toFun := spin_cont.comp ((γ.continuous.comp continuous_fst).prodMk continuous_snd)
            map_zero_left := ?_
            map_one_left := ?_}⟩
  · intro x
    rw [γ.source,spin_root]
    rfl
  · intro x
    rw [γ.target,spin_root,one_smul]
    rfl

open CategoryTheory HomologicalComplex CapHomology

theorem deckMap_homology (h : H) (n : ℕ) :
    homologyMap (singular.map (TopCat.ofHom (deckMap h))) n = 𝟙 _ := by
  obtain ⟨γ⟩ := spin_homotopy h
  have HH : TopCat.Homotopy (TopCat.ofHom (deckMap h)) (𝟙 (TopCat.of Shell)) := γ
  exact (TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor HH CapHomology.Q n).trans
    (by change homologyMap (singular.map (𝟙 (TopCat.of Shell))) n = _
        rw [singular.map_id, homologyMap_id])

end FreePlug
