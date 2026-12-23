-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.CubeBoundary
public import Mathlib.AlgebraicTopology.SingularSet
public import ChiralBand.Joint.SimplexTools

@[expose] public section

/-!
# The two singular triangles of an oriented square

Use Mathlib's standard geometric simplices. The interval on each
directed edge is parametrized from its smaller vertex to its larger
one. The two triangles share their diagonal with the same direction.
-/
noncomputable section
namespace Exterior.Singular
open CategoryTheory Simplicial
open scoped unitInterval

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

theorem edge_apply (b : (S X) _⦋2⦌) (i : Fin 3) (t : I) :
    edge ((S X).δ i b) t = realize b (face i t) := by rfl

theorem face_apply (i j : Fin 3) (t : I) :
    (face i t).weights j = (if i.succAbove 0 = j then 1 - t.val else 0) +
      (if i.succAbove 1 = j then t.val else 0) := by
  rw [face,Convexity.StdSimplex.map_apply,Fin.sum_univ_two,
    Convexity.StdSimplex.line_zero,Convexity.StdSimplex.line_one]

def u (z : Tri) : I := ⟨1 - z.weights 0,sub_nonneg.mpr (Convexity.StdSimplex.weights_apply_le_one z _),
  sub_le_self _ (Convexity.StdSimplex.weights_nonneg (w := z) _)⟩
def v (z : Tri) : I := ⟨z.weights 2,Convexity.StdSimplex.weights_nonneg (w := z) _,Convexity.StdSimplex.weights_apply_le_one z _⟩

theorem continuous_u : Continuous u :=
  (continuous_const.sub (Convexity.StdSimplex.continuous_weights_apply ℝ _)).subtype_mk _
theorem continuous_v : Continuous v :=
  (Convexity.StdSimplex.continuous_weights_apply ℝ _).subtype_mk _

def lower (s : Sq X) : (S X) _⦋2⦌ :=
  (TopCat.toSSetObjEquiv (TopCat.of X) _).symm
    (s.comp ⟨fun z => (u z,v z),continuous_u.prodMk continuous_v⟩)

def upper (s : Sq X) : (S X) _⦋2⦌ :=
  (TopCat.toSSetObjEquiv (TopCat.of X) _).symm
    (s.comp ⟨fun z => (v z,u z),continuous_v.prodMk continuous_u⟩)

def diag (s : Sq X) : Edge X := ⟨fun t => s (t,t),by fun_prop⟩

theorem lower0 (s : Sq X) : edge ((S X).δ 0 (lower s)) = vert s 1 := by
  ext t
  rw [edge_apply]
  change s (u (face 0 t),v (face 0 t)) = s (1,t)
  congr 1
  apply Prod.ext <;> apply Subtype.ext <;> simp [u,v,face_apply,Fin.succAbove]

theorem lower1 (s : Sq X) : edge ((S X).δ 1 (lower s)) = diag s := by
  ext t
  rw [edge_apply]
  change s (u (face 1 t),v (face 1 t)) = s (t,t)
  congr 1
  apply Prod.ext <;> apply Subtype.ext <;> simp [u,v,face_apply,Fin.succAbove]

theorem lower2 (s : Sq X) : edge ((S X).δ 2 (lower s)) = horiz s 0 := by
  ext t
  rw [edge_apply]
  change s (u (face 2 t),v (face 2 t)) = s (t,0)
  congr 1
  apply Prod.ext <;> apply Subtype.ext <;> simp [u,v,face_apply,Fin.succAbove]

theorem upper0 (s : Sq X) : edge ((S X).δ 0 (upper s)) = horiz s 1 := by
  ext t
  rw [edge_apply]
  change s (v (face 0 t),u (face 0 t)) = s (t,1)
  congr 1
  apply Prod.ext <;> apply Subtype.ext <;> simp [u,v,face_apply,Fin.succAbove]

theorem upper1 (s : Sq X) : edge ((S X).δ 1 (upper s)) = diag s := by
  ext t
  rw [edge_apply]
  change s (v (face 1 t),u (face 1 t)) = s (t,t)
  congr 1
  apply Prod.ext <;> apply Subtype.ext <;> simp [u,v,face_apply,Fin.succAbove]

theorem upper2 (s : Sq X) : edge ((S X).δ 2 (upper s)) = vert s 0 := by
  ext t
  rw [edge_apply]
  change s (v (face 2 t),u (face 2 t)) = s (0,t)
  congr 1
  apply Prod.ext <;> apply Subtype.ext <;> simp [u,v,face_apply,Fin.succAbove]

/-- The square with its top side collapsed to vertex 2. -/
def collapse (p : I × I) : Tri := by
  refine Convexity.StdSimplex.ofFun ![(1-p.1.val)*(1-p.2.val),p.1.val*(1-p.2.val),p.2.val] ?_ ?_
  · intro i
    fin_cases i
    · exact mul_nonneg (sub_nonneg.mpr p.1.property.2) (sub_nonneg.mpr p.2.property.2)
    · exact mul_nonneg p.1.property.1 (sub_nonneg.mpr p.2.property.2)
    · exact p.2.property.1
  · simp [Fin.sum_univ_succ]
    ring

theorem continuous_collapse : Continuous collapse := by
  rw [Convexity.StdSimplex.continuous_iff_weights]
  intro i
  fin_cases i <;> simp [collapse] <;> fun_prop

theorem triangle (a : Weight X) (b : (S X) _⦋2⦌) :
    a.w (edge ((S X).δ 1 b)) =
      a.w (edge ((S X).δ 2 b)) + a.w (edge ((S X).δ 0 b)) := by
  let s : Sq X := (realize b).comp ⟨collapse,continuous_collapse⟩
  have bottom : horiz s 0 = edge ((S X).δ 2 b) := by
    ext t
    rw [edge_apply]
    change realize b (collapse (t,0)) = _
    apply congrArg (realize b)
    apply Convexity.StdSimplex.ext_weights
    intro j
    rw [face_apply]
    fin_cases j <;> simp [collapse,Fin.succAbove]
  have right : vert s 1 = edge ((S X).δ 0 b) := by
    ext t
    rw [edge_apply]
    change realize b (collapse (1,t)) = _
    apply congrArg (realize b)
    apply Convexity.StdSimplex.ext_weights
    intro j
    rw [face_apply]
    fin_cases j <;> simp [collapse,Fin.succAbove]
  have left : vert s 0 = edge ((S X).δ 1 b) := by
    ext t
    rw [edge_apply]
    change realize b (collapse (0,t)) = _
    apply congrArg (realize b)
    apply Convexity.StdSimplex.ext_weights
    intro j
    rw [face_apply]
    fin_cases j <;> simp [collapse,Fin.succAbove]
  have top : horiz s 1 = .const I (realize b (collapse (0,1))) := by
    ext t
    change realize b (collapse (t,1)) = realize b (collapse (0,1))
    apply congrArg (realize b)
    apply Convexity.StdSimplex.ext_weights
    intro j
    simp [collapse]
  have h := a.closed s
  rw [bottom,right,left,top,a.zero,add_zero] at h
  exact h.symm

end Exterior.Singular
