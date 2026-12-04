import Mathlib

/-!
# Exact stereographic tubes along the radial images of polytope edges

Source: https://mathoverflow.net/questions/455514/how-to-bulge-out-the-curved-edges-of-the-stereographic-tesseract

The result answers the request for an exact spherical epsilon-tube and the
finite radius of its projected normal sections. A chord between distinct,
non-antipodal vertices on a common centered sphere is sent radially to the
unit sphere, then projected from the north pole. For a bounded tube, the whole
solid is a union of explicit Euclidean balls. The planar circle formula is
for sections normal to the spherical edge, not to its Euclidean image.
-/

namespace OMA.S_mo_455514

noncomputable section

abbrev Vec3 := Fin 3 → ℝ
abbrev Vec4 := Vec3 × ℝ

def dot3 (a b : Vec3) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

def dot4 (a b : Vec4) : ℝ := dot3 a.1 b.1 + a.2 * b.2

def normSq (a : Vec3) : ℝ := dot3 a a

def distSq (a b : Vec3) : ℝ := normSq (fun i => a i - b i)

def sphere (x : Vec4) : Prop := dot4 x x = 1

noncomputable def sphereDist (x y : Vec4) : ℝ := Real.arccos (dot4 x y)

def opposite (x : Vec4) : Vec4 := (fun i => -x.1 i, -x.2)

def chord (a b : Vec4) (t : ℝ) : Vec4 :=
  (fun i => (1 - t) * a.1 i + t * b.1 i, (1 - t) * a.2 + t * b.2)

noncomputable def radial (p : Vec4) : Vec4 :=
  (fun i => p.1 i / Real.sqrt (dot4 p p), p.2 / Real.sqrt (dot4 p p))

noncomputable def edge (a b : Vec4) (t : ℝ) : Vec4 := radial (chord a b t)

def stereo (p : Vec4) : Vec3 := fun i => p.1 i / (1 - p.2)

def inverseStereo (y : Vec3) : Vec4 :=
  (fun i => 2 * y i / (1 + normSq y), (normSq y - 1) / (1 + normSq y))

noncomputable def projectedTube (a b : Vec4) (ε : ℝ) : Set Vec3 :=
  stereo '' {x | sphere x ∧ x.2 ≠ 1 ∧
    ∃ t ∈ Set.Icc (0 : ℝ) 1, sphereDist (edge a b t) x ≤ ε}

def ballCenter (p : Vec4) (c : ℝ) : Vec3 := fun i => p.1 i / (c - p.2)

def ballRadiusSq (p : Vec4) (c : ℝ) : ℝ := (1 - c ^ 2) / (c - p.2) ^ 2

def sectionNormal (p v : Vec4) (c : ℝ) : Vec3 :=
  fun i => (c - p.2) * v.1 i + v.2 * p.1 i

def sectionCenter (p v : Vec4) (c : ℝ) : Vec3 :=
  fun i => ballCenter p c i -
    (v.2 * (1 - c ^ 2) / ((c - p.2) * normSq (sectionNormal p v c))) *
      sectionNormal p v c i

def sectionRadiusSq (p v : Vec4) (c : ℝ) : ℝ :=
  (1 - c ^ 2) / normSq (sectionNormal p v c)

theorem main :
    (∀ (a b : Vec4), dot4 a a = dot4 b b → 0 < dot4 a a → b ≠ opposite a →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, sphere (edge a b t)) ∧
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ Real.pi →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, (edge a b t).2 < Real.cos ε) →
        projectedTube a b ε = {y | ∃ t ∈ Set.Icc (0 : ℝ) 1,
          distSq y (ballCenter (edge a b t) (Real.cos ε)) ≤
            ballRadiusSq (edge a b t) (Real.cos ε)}) ∧
    (∀ (p v : Vec4) (c : ℝ), sphere p → sphere v → dot4 p v = 0 →
      p.2 < c → -1 < c → c < 1 →
      0 < normSq (sectionNormal p v c) ∧ 0 < sectionRadiusSq p v c ∧
      dot3 (sectionNormal p v c) (sectionCenter p v c) = c * v.2 ∧
      stereo '' {x | sphere x ∧ x.2 ≠ 1 ∧ dot4 p x = c ∧ dot4 v x = 0} =
        {y | dot3 (sectionNormal p v c) y = c * v.2 ∧
          distSq y (sectionCenter p v c) = sectionRadiusSq p v c}) := by
  sorry

end
end OMA.S_mo_455514
