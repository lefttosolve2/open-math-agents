import OMAReductions.R_opg_behzads_conjecture_R2_H2_R1

-- Credit: @dogaozden

open OMA.S_opg_behzads_conjecture

theorem OMA.BehzadComplete.cancel {m c x y : ℕ} (hx : x < m) (hy : y < m)
    (h : (c + x) % m = (c + y) % m) : x = y := by
  have h' : c + x ≡ c + y [MOD m] := h
  have := Nat.ModEq.add_left_cancel' c h'
  unfold Nat.ModEq at this
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

theorem OMA.BehzadComplete.cancel_two {m x y : ℕ} (hm : Odd m) (hx : x < m) (hy : y < m)
    (h : (2 * x) % m = (2 * y) % m) : x = y := by
  have h' : 2 * x ≡ 2 * y [MOD m] := h
  have hc : Nat.gcd m 2 = 1 := by
    rw [Nat.gcd_comm, Nat.gcd_rec, Nat.odd_iff.mp hm, Nat.gcd_one_left]
  have := Nat.ModEq.cancel_left_of_coprime hc h'
  unfold Nat.ModEq at this
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

theorem OMA.R_opg_behzads_conjecture_R2_H2_R1.H1_holds :
    OMA.R_opg_behzads_conjecture_R2_H2_R1.H1 := by
  intro V _ G _ hΔ hcard
  classical
  set Δ := G.maxDegree with hΔdef
  set m := 2 * ((Δ + 1) / 2) + 1 with hm
  have hmodd : Odd m := ⟨(Δ + 1) / 2, rfl⟩
  have hm1 : Δ + 1 ≤ m := by omega
  have hm2 : m ≤ Δ + 2 := by omega
  have hmpos : 0 < m := by omega
  let e := Fintype.equivFin V
  let i : V → ℕ := fun v => (e v : ℕ)
  have hi : ∀ v, i v < m := fun v => by
    have := (e v).isLt
    simp only [i]; omega
  have hinj : ∀ u v, i u = i v → u = v := fun u v h => e.injective (Fin.ext h)
  let f : Sym2 V → ℕ := Sym2.lift ⟨fun a b => (i a + i b) % m, fun a b => by
    simp only [Nat.add_comm]⟩
  have hf : ∀ a b, f s(a, b) = (i a + i b) % m := fun a b => rfl
  refine ⟨fun v => ⟨(2 * i v) % m, by have := Nat.mod_lt (2 * i v) hmpos; omega⟩,
    fun z => ⟨f z.1, ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨z, hz⟩ := z
    induction z using Sym2.ind with
    | h a b => rw [hf]; have := Nat.mod_lt (i a + i b) hmpos; omega
  · intro u v huv heq
    have h2 : (2 * i u) % m = (2 * i v) % m := by simpa using congrArg Fin.val heq
    exact G.ne_of_adj huv (hinj _ _ (OMA.BehzadComplete.cancel_two hmodd (hi u) (hi v) h2))
  · rintro ⟨z, hz⟩ ⟨w, hw⟩ hne ⟨v, hvz, hvw⟩ heq
    obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.mp hvz
    obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp hvw
    have h2 : f s(v, a) = f s(v, b) := by simpa using congrArg Fin.val heq
    rw [hf, hf] at h2
    have hab := hinj _ _ (OMA.BehzadComplete.cancel (hi a) (hi b) h2)
    subst hab
    exact hne rfl
  · rintro ⟨z, hz⟩ v hvz heq
    obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.mp hvz
    have hadj : G.Adj v a := hz
    have h2 : f s(v, a) = (2 * i v) % m := by simpa using congrArg Fin.val heq
    rw [hf, two_mul] at h2
    have hva := hinj _ _ (OMA.BehzadComplete.cancel (hi a) (hi v) h2)
    exact G.ne_of_adj hadj hva.symm
