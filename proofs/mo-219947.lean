import OMAStatements.S_mo_219947

open OMA.S_mo_219947

private def prodFiltered (p q : ℕ) : List ℕ :=
  ((List.range ((p - 1) * (q - 1))).map (· + 1)).filter fun x =>
    (List.range (p - 1)).any fun a => decide (x % (a + 1) = 0 ∧ x / (a + 1) < q)

private lemma mem_prodFiltered (p q x : ℕ) :
    x ∈ prodFiltered p q ↔ x ∈ prodSet p q := by
  simp only [prodFiltered, prodSet, List.mem_filter, List.mem_map, List.mem_range,
    List.any_eq_true, decide_eq_true_eq, Finset.mem_image, Finset.mem_product, Finset.mem_Ioo,
    Prod.exists]
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, a, ha, hmod, hdiv⟩
    refine ⟨a + 1, (k + 1) / (a + 1), ⟨⟨by omega, by omega⟩, ⟨?_, hdiv⟩⟩, ?_⟩
    · have hmul : (a + 1) * ((k + 1) / (a + 1)) = k + 1 :=
        Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
      exact Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hmul; omega)
    · exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
  · rintro ⟨a, b, ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, rfl⟩
    refine ⟨⟨a * b - 1, ?_, ?_⟩, a - 1, by omega, ?_, ?_⟩
    · have ha : a ≤ p - 1 := by omega
      have hb : b ≤ q - 1 := by omega
      have hmul := Nat.mul_le_mul ha hb
      have hpos : 0 < a * b := Nat.mul_pos ha1 hb1
      omega
    · have hpos : 0 < a * b := Nat.mul_pos ha1 hb1
      omega
    · rw [Nat.sub_add_cancel ha1]
      exact Nat.mul_mod_right a b
    · rw [Nat.sub_add_cancel ha1, Nat.mul_div_cancel_left b ha1]
      exact hb2

private lemma prodSet_card_eq (p q : ℕ) : (prodSet p q).card = (prodFiltered p q).length := by
  have hnd : (prodFiltered p q).Nodup :=
    ((List.nodup_range).map (fun _ _ h => Nat.succ.inj h)).filter _
  have heq : prodSet p q = (prodFiltered p q).toFinset := by
    ext x
    rw [List.mem_toFinset, mem_prodFiltered]
  rw [heq, List.toFinset_card_of_nodup hnd]

theorem OMA.solution : type_of% @OMA.S_mo_219947.main := by
  simp only [prodSet_card_eq]
  decide +kernel
