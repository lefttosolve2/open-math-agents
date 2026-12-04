import OMAStatements.S_mo_92869

open SimpleGraph Finset

theorem OMA.solution : type_of% @OMA.S_mo_92869.main := by
  classical
  intro V _ _ G _ ht ht'
  obtain ⟨iso⟩ := ht'
  have hreg (v w : V) : G.degree v = G.degree w := by
    obtain ⟨e, he⟩ := ht v w
    have hd := (SimpleGraph.Iso.degree_eq e v).symm
    change G.degree v = G.degree (e v) at hd
    rwa [he] at hd
  have hdeg (v : V) : 2 * G.degree v + 1 = Fintype.card V := by
    have h := SimpleGraph.Iso.degree_eq iso (iso.symm v)
    rw [iso.apply_symm_apply, hreg (iso.symm v) v, degree_compl] at h
    have hn := G.degree_lt_card_verts v
    omega
  refine ⟨?_, hdeg⟩
  by_cases hV : Nonempty V
  · right
    obtain ⟨v⟩ := hV
    have hs := G.sum_degrees_eq_twice_card_edges
    simp_rw [hreg _ v] at hs
    simp only [sum_const, card_univ, nsmul_eq_mul] at hs
    have hd := hdeg v
    have hp : Fintype.card V % 2 = 1 := by omega
    have hmul := congrArg (fun n : ℕ => n % 2) hs
    change (Fintype.card V * G.degree v) % 2 = (2 * G.edgeFinset.card) % 2 at hmul
    rw [Nat.mul_mod_right, Nat.mul_mod, hp, one_mul, Nat.mod_mod] at hmul
    omega
  · left
    let : IsEmpty V := not_nonempty_iff.mp hV
    simp
