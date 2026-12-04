import OMAStatements.S_mo_365192

open Matrix Polynomial CategoryTheory Simplicial OMA.S_mo_365192

namespace OMA.MO365192

lemma gen_sq : gen * gen = 1 := by decide
lemma gen_ne : gen ≠ 1 := by decide

def rotationPath {R : Type*} [CommRing R] (s : R) : Matrix (Fin 2) (Fin 2) R :=
  !![1-s^2, 2*s-s^3; -s, 1-s^2]

def path {R : Type*} [CommRing R] (s : R) : Matrix (Fin 2) (Fin 2) R :=
  rotationPath s ^ 2

lemma rotation_det {R : Type*} [CommRing R] (s : R) : (rotationPath s).det = 1 := by
  rw [Matrix.det_fin_two]
  simp [rotationPath]
  ring

lemma path_det {R : Type*} [CommRing R] (s : R) : (path s).det = 1 := by
  simp [path, Matrix.det_pow, rotation_det]

lemma path_zero {R : Type*} [CommRing R] : path (0 : R) = 1 := by
  have h : rotationPath (0 : R) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotationPath]
  simp [path, h]

lemma path_one {R : Type*} [CommRing R] : path (1 : R) = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [path, rotationPath, pow_two, Matrix.mul_apply, Fin.sum_univ_two]

lemma no_involution_path (A : Matrix (Fin 2) (Fin 2) ℚ[X])
    (hA : A * A = 1) (h0 : (evalRingHom 0).mapMatrix A = 1)
    (h1 : (evalRingHom 1).mapMatrix A = -1) : False := by
  have hmul : (A + 1) * (A - 1) = 0 := by
    rw [Matrix.mul_sub, Matrix.add_mul, one_mul, Matrix.mul_one, hA, add_comm, sub_self]
  have hdet : (A + 1).det ≠ 0 := by
    intro h
    have hz := congrArg (evalRingHom (0 : ℚ)) h
    rw [RingHom.map_det, map_add, map_one, h0, map_zero] at hz
    rw [← two_smul ℚ (1 : Matrix (Fin 2) (Fin 2) ℚ), Matrix.det_smul] at hz
    norm_num at hz
  have hd : (A + 1).det • (A - 1) = 0 := by
    have he := congrArg (fun M => (A + 1).adjugate * M) hmul
    rw [Matrix.mul_zero, ← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, one_mul] at he
    exact he
  have heq : A = 1 := by
    apply sub_eq_zero.mp
    exact (smul_eq_zero.mp hd).resolve_left hdet
  have hh := congrArg (fun M => M 0 0) h1
  norm_num [heq] at hh

def pathSL {R : Type} [CommRing R] (s : R) : SL R := ⟨path s, path_det s⟩

def lifted (R : Type) [CommRing R] (s : R) (g : C₂) : SL R :=
  if g = 1 then 1 else pathSL s

lemma path_natural {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (s : R) :
    Matrix.SpecialLinearGroup.map f (pathSL s) = pathSL (f s) := by
  apply Subtype.ext
  change f.mapMatrix (path s) = path (f s)
  rw [path, path, map_pow]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotationPath, map_ofNat]

lemma bmap_comp {M N P : Type} [Monoid M] [Monoid N] [Monoid P]
    (f : M →* N) (g : N →* P) : bmap (g.comp f) = bmap f ≫ bmap g := by
  exact nerveFunctor.map_comp (SingleObj.mapHom M N f).toCatHom (SingleObj.mapHom N P g).toCatHom

lemma bmap_injective {M N : Type} [Monoid M] [Monoid N] :
    Function.Injective (@bmap M N _ _) := by
  intro f g h
  apply (SingleObj.mapHom M N).injective
  exact congrArg Cat.Hom.toFunctor (nerveFunctor.map_injective
    (X := Cat.of (SingleObj M)) (Y := Cat.of (SingleObj N)) h)

lemma bmap_exists {M N : Type} [Monoid M] [Monoid N] (a : B M ⟶ B N) :
    ∃ f : M →* N, bmap f = a := by
  obtain ⟨F, hF⟩ := nerveFunctor.map_surjective (X := Cat.of (SingleObj M)) (Y := Cat.of (SingleObj N)) a
  let FF : SingleObj M ⥤ SingleObj N := F.toFunctor
  refine ⟨(SingleObj.mapHom M N).symm FF, ?_⟩
  exact (congrArg nerveMap ((SingleObj.mapHom M N).apply_symm_apply FF)).trans hF

end OMA.MO365192

open OMA.MO365192

local instance : Algebra.Smooth ℚ ℚ := ⟨inferInstance, inferInstance⟩
local instance : Algebra.Smooth ℚ ℚ[X] := ⟨inferInstance, inferInstance⟩

theorem OMA.solution : type_of% @OMA.S_mo_365192.main := by
  constructor
  · refine ⟨⟨fun R _ _ => lifted R, ?_, ?_, ?_⟩⟩
    · intro R _ _
      funext g
      by_cases hg : g = 1 <;> simp [lifted, hg]
      exact Subtype.ext path_zero
    · intro R _ _
      funext g
      by_cases hg : g = 1 <;> simp [lifted, endSign, hg]
      exact Subtype.ext path_one
    · intro R S _ _ _ _ f t g
      by_cases hg : g = 1 <;> simp [lifted, hg, path_natural]
  · rintro ⟨h⟩
    obtain ⟨F, hF⟩ := bmap_exists (h.atParameter ℚ[X] X)
    have he (t : ℚ) : bmap ((Matrix.SpecialLinearGroup.map (evalRingHom t)).comp F) =
        h.atParameter ℚ t := by
      rw [bmap_comp, hF, h.natural]
      simp
    have he0 := bmap_injective ((he 0).trans (h.zero ℚ))
    have he1 := bmap_injective ((he 1).trans (h.one ℚ))
    have hm : F gen * F gen = 1 := by rw [← map_mul, gen_sq, map_one]
    have hz := congrArg (fun f : C₂ →* SL ℚ => (f gen).val) he0
    have ho := congrArg (fun f : C₂ →* SL ℚ => (f gen).val) he1
    apply no_involution_path (F gen).val
    · exact congrArg Subtype.val hm
    · exact hz
    · simpa [endSign, gen_ne, signSL] using ho
