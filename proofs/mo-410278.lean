import OMAStatements.S_mo_410278
open OMA.S_mo_410278
open Polynomial

def mo410278Entry (i j : Fin 4) : ℕ :=
  if i.val = 0 then 0
  else if i.val = 1 then if j.val = 1 then 0 else 1
  else if i.val = 2 then if j.val = 0 then 1 else if j.val = 1 then 2 else 0
  else if j.val = 0 then 2 else if j.val = 2 then 1 else 0

def mo410278Config (i j : Fin 4) : ℂ × ℂ :=
  (mo410278Entry i j, 1)

set_option maxHeartbeats 1000000 in
lemma mo410278InZ : InZ mo410278Config := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j _ h
    have h' := congrArg Prod.snd h
    simp [mo410278Config] at h'
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [mo410278Config, mo410278Entry, br, Fin.ext_iff, Fin.val_ofNat] at *
  · intro i j k hij hik hjk
    have h : crossC (mo410278Config i j) (mo410278Config i k)
        (mo410278Config j i) (mo410278Config k i) = 0 ∨
        crossC (mo410278Config i j) (mo410278Config i k)
        (mo410278Config j i) (mo410278Config k i) = 1 := by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> (try contradiction) <;>
        first
        | left
          norm_num [mo410278Config, mo410278Entry, crossC, br, Fin.val_ofNat]
          done
        | right
          unfold crossC
          apply (div_eq_iff _).2
          all_goals norm_num [mo410278Config, mo410278Entry, br, Fin.val_ofNat]
    rcases h with h | h <;> simp [h]
  · intro i j k hij hjk
    have h : crossH (mo410278Config j k) (mo410278Config k i) (mo410278Config i j)
        (mo410278Config k j) (mo410278Config i k) (mo410278Config j i) = 0 := by
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        norm_num [mo410278Config, mo410278Entry, crossH, br, Fin.lt_def, Fin.val_ofNat] at *
    simp [h]

lemma mo410278Poly : pPoly mo410278Config 2 = pPoly mo410278Config 3 := by
  classical
  unfold pPoly
  rw [show Finset.univ.erase (2 : Fin 4) = {0, 1, 3} by decide,
      show Finset.univ.erase (3 : Fin 4) = {0, 1, 2} by decide]
  rw [Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 3} : Finset (Fin 4))),
      Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({3} : Finset (Fin 4))),
      Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
      Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2} : Finset (Fin 4)))]
  simp only [Finset.prod_singleton]
  let f (a : ℕ) : ℂ[X] := C 1 * X - C (a : ℂ)
  change f 1 * (f 2 * f 0) = f 2 * (f 0 * f 1)
  ac_rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_410278.main) := by
  intro h
  have hd : Dval mo410278Config = 0 := by
    unfold Dval
    suffices he : (Matrix.of fun (m i : Fin 4) =>
        (pPoly mo410278Config i).coeff m.val).det = 0 by
      rw [he, zero_div]
    exact Matrix.det_zero_of_column_eq (i := (2 : Fin 4)) (j := 3)
      (by decide) (fun m => by simp [mo410278Poly])
  have hh := h 4 (by decide) mo410278Config mo410278InZ
  norm_num [hd] at hh
