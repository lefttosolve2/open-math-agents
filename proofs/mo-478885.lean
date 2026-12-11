import OMAStatements.S_mo_478885
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open OMA.S_mo_478885
open scoped BigOperators

universe u v w

namespace OMA.Mo478885Proof

private theorem pow_add' (p a b : ℕ) :
    pPow p (a + b) = pPow p a * pPow p b := by
  unfold pPow
  rw [pow_add, Nat.cast_mul]

private theorem loc_bij {p : ℕ} {A : PadicMod.{u} p} {B : PadicMod.{v} p}
    (f : PadicHom A B)
    (hf : Function.Injective f.toAddHom)
    (hs : ∀ b : B.carrier, ∃ (k : ℕ) (a : A.carrier),
      f.toAddHom a = B.smul (pPow p k) b) :
    Function.Bijective (locPMap f).toAddHom := by
  constructor
  · intro x y h
    induction x using Quotient.ind with
    | _ x =>
      induction y using Quotient.ind with
      | _ y =>
        change Quotient.mk (locPSetoid B) (f.toAddHom x.1, x.2) =
          Quotient.mk (locPSetoid B) (f.toAddHom y.1, y.2) at h
        obtain ⟨m, hm⟩ := Quotient.exact h
        change B.smul (pPow p (m + y.2)) (f.toAddHom x.1) =
          B.smul (pPow p (m + x.2)) (f.toAddHom y.1) at hm
        apply Quotient.sound
        refine ⟨m, hf ?_⟩
        rw [f.map_smul, f.map_smul]
        exact hm
  · intro y
    induction y using Quotient.ind with
    | _ y =>
      obtain ⟨k, a, ha⟩ := hs y.1
      refine ⟨Quotient.mk (locPSetoid A) (a, y.2 + k), ?_⟩
      change Quotient.mk (locPSetoid B) (f.toAddHom a, y.2 + k) =
        Quotient.mk (locPSetoid B) y
      apply Quotient.sound
      refine ⟨0, ?_⟩
      change B.smul (pPow p (0 + y.2)) (f.toAddHom a) =
        B.smul (pPow p (0 + (y.2 + k))) y.1
      rw [Nat.zero_add, Nat.zero_add, ha, pow_add', B.mul_smul]

private theorem torsion_loc {p : ℕ} {A : PadicMod.{u} p} {B : PadicMod.{v} p}
    {T : PadicMod.{w} p}
    (f : PadicHom A B) (g : PadicHom B T)
    (hf : Function.Injective f.toAddHom) (hex : ExactAt f g)
    (ht : IsPPowerTorsion T) : Function.Bijective (locPMap f).toAddHom := by
  apply loc_bij f hf
  intro b
  obtain ⟨k, hk⟩ := ht (g.toAddHom b)
  have hz : g.toAddHom (B.smul (pPow p k) b) = 0 := (g.map_smul _ _).trans hk
  obtain ⟨a, ha⟩ := (hex _).mp hz
  exact ⟨k, a, ha⟩

private theorem limit_bij {p n : ℕ} {d : ℕ → ℕ} {N : ℕ → ModSys p}
    {P : ModSys p} (K : LevelKunneth n d N P)
    (hK : ∀ s, Function.Bijective (K.κ s)) :
    Function.Bijective (kunnethLim K).toAddHom := by
  classical
  constructor
  · intro x y h
    funext i j
    apply Subtype.ext
    funext s
    have hs := congrArg (fun z : (invLim P).carrier => z.1 s) h
    exact congrFun (congrFun ((hK s).1 hs) i) j
  · intro y
    let e := fun s => Equiv.ofBijective (K.κ s) (hK s)
    let u := fun s => (e s).symm (y.1 s)
    have hu (s : ℕ) : K.κ s (u s) = y.1 s := (e s).apply_symm_apply _
    have hc (s : ℕ) :
        (fun i j => (N (n - i.1)).proj s (u (s + 1) i j)) = u s := by
      apply (hK s).1
      rw [← K.compat, hu, hu]
      exact y.2 s
    refine ⟨fun i j => ⟨fun s => u s i j, fun s => congrFun (congrFun (hc s) i) j⟩, ?_⟩
    exact Subtype.ext (funext hu)

private theorem zero_inj {p : ℕ} (M : PadicMod.{v} p) :
    Function.Injective (zeroToPadicHom M).toAddHom := by
  intro x y _
  exact Subsingleton.elim (α := PUnit) x y

private theorem zero_exact {p : ℕ} (M : PadicMod.{v} p) :
    ExactAt (zeroToPadicHom M) (idPadicHom M) := by
  intro b
  change b = 0 ↔ ∃ _ : PUnit, 0 = b
  exact ⟨fun h => ⟨PUnit.unit, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩

private theorem zmod_torsion (p : ℕ) : IsPPowerTorsion (zmodPadicMod p) := by
  intro x
  let y : ZMod p := x
  refine ⟨1, ?_⟩
  change ZMod.castHom (by rw [pow_one]) (ZMod p)
    ((p ^ 1 : ℕ) : ZMod (p ^ 1)) * y = (0 : ZMod p)
  rw [map_natCast, pow_one, ZMod.natCast_self, zero_mul]

private theorem zmod_not_surj (p : ℕ) (hp : 2 ≤ p) :
    ¬ Function.Surjective (zeroToPadicHom (zmodPadicMod p)).toAddHom := by
  intro h
  obtain ⟨a, ha⟩ := h (show (zmodPadicMod p).carrier from (1 : ZMod p))
  change (0 : ZMod p) = 1 at ha
  have hd := (ZMod.natCast_eq_zero_iff 1 p).mp (by simpa only [Nat.cast_one] using ha.symm)
  have := Nat.le_of_dvd (by decide : 0 < 1) hd
  omega

private theorem sum_get {α β : Type*} [AddCommMonoid β] (L : List α) (f : α → β) :
    (∑ k : Fin L.length, f (L.get k)) = (L.map f).sum := by
  rw [← List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map L f)

private theorem diag_obstruction (p : ℕ) (hp : Nat.Prime p) :
    ¬ ∃ L : List (InfFreeLim p × InfFreeLim p), evalTensorList p L = diagElem p := by
  classical
  rintro ⟨L, hL⟩
  let I := Fin (L.length + 1)
  let t : ℕ := ∑ i : I, i.val
  let s := t + L.length + 1
  let R := ZMod (p ^ s)
  let U : Matrix I I R := fun i =>
    Fin.snoc (fun k : Fin L.length => ((L.get k).1.1 s).1 i.val) 0
  let V : Matrix I I R := fun k j =>
    (Fin.snoc (fun l : Fin L.length => ((L.get l).2.1 s).1 j.val) (0 : R) : I → R) k
  let D : Matrix I I R := Matrix.diagonal (fun i => (p : R) ^ i.val)
  have hUV : U * V = D := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp only [U, V, Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero]
    let f (uv : InfFreeLim p × InfFreeLim p) : R :=
      (uv.1.1 s).1 i.val * (uv.2.1 s).1 j.val
    calc
      _ = (L.map f).sum := sum_get L f
      _ = D i j := ?_
    have h := congrArg (fun F : InfFreeSqLim p => (F.1 s).1 i.val j.val) hL
    change (L.map f).sum =
      (if i.val = j.val ∧ i.val < s then ((p ^ i.val : ℕ) : R) else 0) at h
    rw [h]
    have hi : i.val < s := by
      have hh := i.isLt
      dsimp [s]
      omega
    by_cases hij : i = j
    · subst j
      simp [D, hi, Nat.cast_pow]
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp [D, hij, hne]
  have hU : U.det = 0 :=
    Matrix.det_eq_zero_of_column_eq_zero (Fin.last L.length) (by intro i; simp only [U, Fin.snoc_last])
  have hz : D.det = 0 := by rw [← hUV, Matrix.det_mul, hU, zero_mul]
  change (Matrix.diagonal (fun i : I => (p : R) ^ i.val)).det = 0 at hz
  rw [Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum] at hz
  have hc : ((p ^ t : ℕ) : ZMod (p ^ s)) = 0 := by
    rw [Nat.cast_pow]
    exact hz
  have hd := (ZMod.natCast_eq_zero_iff (p ^ t) (p ^ s)).mp hc
  have hlt : p ^ t < p ^ s := pow_lt_pow_right₀ hp.one_lt (by dsimp [s]; omega)
  exact (not_le_of_gt hlt) (Nat.le_of_dvd (pow_pos hp.pos _) hd)

end OMA.Mo478885Proof

open OMA.Mo478885Proof

theorem OMA.solution : type_of% @OMA.S_mo_478885.main := by
  refine ⟨?_, ?_, ?_, diag_obstruction⟩
  · intro p n d N P K hK
    have hb := limit_bij K hK
    refine ⟨hb, loc_bij _ hb.1 ?_⟩
    intro b
    obtain ⟨a, ha⟩ := hb.2 b
    refine ⟨0, a, ?_⟩
    have h0 : pPow p 0 = 1 := by simp [pPow]
    rw [h0, (invLim P).one_smul]
    exact ha
  · intro p K P T ι τ hi he ht
    exact torsion_loc ι τ hi he ht
  · intro p hp
    refine ⟨zero_inj _, zero_exact _, zmod_torsion p, zmod_not_surj p hp, ?_⟩
    exact torsion_loc _ (idPadicHom _) (zero_inj _) (zero_exact _) (zmod_torsion p)
