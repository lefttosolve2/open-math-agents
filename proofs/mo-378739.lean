import OMAStatements.S_mo_378739

open OMA.S_mo_378739

namespace OMA.P_mo_378739

open scoped ContDiff
open ContinuousLinearMap

abbrev a : Sym (Fin 2) 2 := pairIndex 0 0
abbrev b : Sym (Fin 2) 2 := pairIndex 0 1
abbrev c : Sym (Fin 2) 2 := pairIndex 1 1

lemma ab : a ≠ b := by decide +kernel
lemma ac : a ≠ c := by decide +kernel
lemma bc : b ≠ c := by decide +kernel
lemma baIndex : pairIndex (1 : Fin 2) 0 = b := Sym.cons_swap _ _ _

noncomputable def coord {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (I : Sym (Fin 2) k) : (E × Layer 2 1 k) →L[ℝ] ℝ :=
  (proj I).comp ((proj (0 : Fin 1)).comp (snd ℝ E (Layer 2 1 k)))

noncomputable def lag (z : Jet2 2 1) : ℝ :=
  coord a z * coord c z - coord b z * coord b z

lemma dlag (z v : Jet2 2 1) :
    lineDeriv ℝ lag z v =
      coord a v * coord c z + coord a z * coord c v -
        (coord b v * coord b z + coord b z * coord b v) := by
  unfold lag
  have ha := (coord (E := Jet1 2 1) a).hasFDerivAt (x := z)
  have hb := (coord (E := Jet1 2 1) b).hasFDerivAt (x := z)
  have hc := (coord (E := Jet1 2 1) c).hasFDerivAt (x := z)
  convert (((ha.mul hc).sub (hb.mul hb)).hasLineDerivAt v).lineDeriv using 1
  · rfl
  · simp [smul_eq_mul] <;> ring

lemma pzero (i : Fin 2) : partialP (0 : Fin 1) i lag = fun _ => 0 := by
  funext z
  rw [partialP, dlag]
  simp [coord]

lemma q00 : partialQ (0 : Fin 1) 0 0 lag = fun z => 1 * coord c z := by
  funext z
  rw [partialQ, dlag]
  simp [coord, Pi.single_apply, ab, ac, Ne.symm ab, Ne.symm ac]

lemma q01 : partialQ (0 : Fin 1) 0 1 lag = fun z => (-1) * coord b z := by
  funext z
  rw [partialQ, dlag]
  norm_num [coord, Pi.single_apply, ab, bc, Ne.symm ab, Ne.symm bc]
  ring

lemma q10 : partialQ (0 : Fin 1) 1 0 lag = fun z => (-1) * coord b z := by
  funext z
  rw [partialQ, dlag, baIndex]
  norm_num [coord, Pi.single_apply, ab, bc, Ne.symm ab, Ne.symm bc]
  ring

lemma q11 : partialQ (0 : Fin 1) 1 1 lag = fun z => 1 * coord a z := by
  funext z
  rw [partialQ, dlag]
  simp [coord, Pi.single_apply, ac, bc, Ne.symm ac, Ne.symm bc]

lemma dcoord {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (d : ℝ) (I : Sym (Fin 2) k) (z v : E × Layer 2 1 k) :
    lineDeriv ℝ (fun z => d * coord I z) z v = d * v.2 0 I := by
  have h := (coord (E := E) I).hasFDerivAt (x := z)
  simpa [coord, smul_eq_mul] using ((h.const_mul d).hasLineDerivAt v).lineDeriv

lemma t2 (j : Fin 2) (d : ℝ) (I : Sym (Fin 2) 2) :
    total2 j (fun z => d * coord I z) = fun z => d * coord (Sym.cons j I) z := by
  funext z
  rw [total2, dcoord]
  rfl

lemma t3 (i : Fin 2) (d : ℝ) (I : Sym (Fin 2) 3) (z : Jet4 2 1) :
    total3 i (fun z => d * coord I z) z = d * z.2 0 (Sym.cons i I) := by
  rw [total3, dcoord]

lemma h1 : Sym.cons (0 : Fin 2) (Sym.cons 0 c) = Sym.cons 0 (Sym.cons 1 b) := by
  exact congrArg (Sym.cons 0) (Sym.cons_swap 0 1 (Sym.cons 1 Sym.nil))

lemma h2 : Sym.cons (1 : Fin 2) (Sym.cons 0 b) = Sym.cons 1 (Sym.cons 1 a) := by
  apply congrArg (Sym.cons 1)
  exact (congrArg (Sym.cons 0) (Sym.cons_swap 0 1 (Sym.nil : Sym (Fin 2) 0))).trans
    (Sym.cons_swap 0 1 (Sym.cons 0 Sym.nil))

lemma ec (w : Jet4 2 1) : euler lag 0 w = partialY 0 lag w.1.1 := by
  simp only [euler, pzero, Fin.sum_univ_two, q00, q01, q10, q11, t2, t3]
  have hz (i : Fin 2) : total2 i (fun _ : Jet2 2 1 => (0 : ℝ)) w.1 = 0 := by
    simp [total2, lineDeriv, deriv_const]
  rw [hz, hz, h1, h2]
  ring

lemma non_gms : ¬ GMS (jetDomain (Set.univ : Set (Point 2 1))) lag := by
  intro h
  have hh := (h (0 : Jet2 2 1) (by trivial) 0 0).1 0 0 1 1
  rw [q11, partialQ, dcoord] at hh
  norm_num [Pi.single_apply] at hh

end OMA.P_mo_378739

open OMA.P_mo_378739
open scoped ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_378739.main) := by
  intro h
  apply non_gms
  apply (h 2 1 Set.univ isOpen_univ lag _).mp
  · intro z hz σ r r' s s'
    rw [Subsingleton.elim σ (0 : Fin 1), ec, ec]
  · have ha : ContDiff ℝ ∞ (coord (E := Jet1 2 1) a) :=
      (coord (E := Jet1 2 1) a).contDiff
    have hb : ContDiff ℝ ∞ (coord (E := Jet1 2 1) b) :=
      (coord (E := Jet1 2 1) b).contDiff
    have hc : ContDiff ℝ ∞ (coord (E := Jet1 2 1) c) :=
      (coord (E := Jet1 2 1) c).contDiff
    exact ((ha.mul hc).sub (hb.mul hb)).contDiffOn
