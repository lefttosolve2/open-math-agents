import OMAStatements.S_mo_374706

/-!
A continuous ring endomorphism of ℂ fixes ℝ, so it is an `ℝ`-algebra map and hence the identity
or conjugation (Mathlib's `Complex.ringHom_eq_id_or_conj_of_continuous`).
Joint work of MELBKIMT and Claude.
-/

theorem OMA.solution : type_of% @OMA.S_mo_374706.main :=
  fun _ hf => Complex.ringHom_eq_id_or_conj_of_continuous hf
