import OMAStatements.S_arxiv_2205_04508

open OMA.S_arxiv_2205_04508

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_04508.main := by
  intro C G _ _ _ _ val word hw
  let : MulLeftMono G := ⟨fun a {_ _} h =>
    (show StrictMono (fun b : G => a * b) from fun _ _ hlt =>
      mul_lt_mul_right hlt a).monotone h⟩
  have hlen : 0 < word.length := List.length_pos_iff.mpr hw
  constructor
  · rintro ⟨f, hf, hanti⟩
    by_contra! h
    let residue (i : ℕ) : Fin word.length := ⟨f i % word.length, Nat.mod_lt _ hlen⟩
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite residue
    have impossible (a b : ℕ) (hab : a < b) (he : residue a = residue b) : False := by
      have hmod : f a % word.length = f b % word.length := congrArg Fin.val he
      have hquot := Nat.div_le_div_right (hf.monotone hab.le) (c := word.length)
      have hpow := pow_le_pow_right' h hquot
      have hprefix : prefixValue val word (f a) ≤ prefixValue val word (f b) := by
        unfold prefixValue
        rw [hmod]
        exact mul_le_mul_left hpow _
      exact (not_lt_of_ge hprefix) (hanti hab)
    rcases lt_or_gt_of_ne hij with hij | hji
    · exact impossible i j hij heq
    · exact impossible j i hji heq.symm
  · intro h
    refine ⟨fun n => n * word.length, fun _ _ hij => Nat.mul_lt_mul_of_pos_right hij hlen, ?_⟩
    intro i j hij
    simp only [prefixValue, Nat.mul_div_cancel _ hlen, Nat.mul_mod_left, List.take_zero,
      List.map_nil, List.prod_nil, mul_one]
    exact pow_lt_pow_right' (M := Gᵒᵈ) h hij
