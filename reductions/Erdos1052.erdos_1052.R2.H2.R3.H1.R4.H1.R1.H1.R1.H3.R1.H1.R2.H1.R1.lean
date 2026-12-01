import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H3_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H3_R1_H1_R2_H1_R1

open scoped Classical

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ t : ℕ, ∀ S : Finset ℕ,
      let a := 4*t+2
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      ∀ P : Finset ℕ, P ⊆ S.filter (fun p =>
        (p ∣ 2 ^ (2*t+1) + 1 + 2 ^ (t+1) ∧ 1 + p = 2 * ordCompl[2] (1 + p)) ∧
        let q := ordCompl[2] (1 + p)
        q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1) →
        (∀ x ∈ P, ∀ y ∈ P, x < y →
          orderOf (2 : ZMod x) ≠ orderOf (2 : ZMod y) ∧
          orderOf (2 : ZMod x) ∣ orderOf (2 : ZMod y)) → P.card ≤ K

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ t : ℕ, ∀ S : Finset ℕ,
      let a := 4*t+2
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      ∀ P : Finset ℕ, P ⊆ S.filter (fun p =>
        (p ∣ 2 ^ (2*t+1) + 1 + 2 ^ (t+1) ∧ 1 + p = 2 * ordCompl[2] (1 + p)) ∧
        let q := ordCompl[2] (1 + p)
        q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1) →
        (∀ x ∈ P, ∀ y ∈ P, x < y →
          orderOf (2 : ZMod x) ≠ orderOf (2 : ZMod y) ∧
          orderOf (2 : ZMod y) ∣ orderOf (2 : ZMod x)) → P.card ≤ K

lemma packing (r : ℕ → ℕ → Prop) (sym : ∀ x y, r x y → r y x) (h w : ℕ) (D : Finset ℕ)
    (hc : ∀ C ⊆ D, (C : Set ℕ).Pairwise (fun x y => r x y) → C.card ≤ h)
    (hi : ∀ C ⊆ D, (C : Set ℕ).Pairwise (fun x y => ¬ r x y) → C.card ≤ w) :
    D.card < 2 ^ (h+w+1) := by
  classical
  by_cases hn : D.Nonempty
  · let m := D.min' hn
    have hm : m ∈ D := D.min'_mem hn
    let A := (D.erase m).filter (fun x => r m x)
    let B := (D.erase m).filter (fun x => ¬ (r m x))
    have partition : A.card + B.card = (D.erase m).card :=
      Finset.card_filter_add_card_filter_not ..
    have hs : (D.erase m).card + 1 = D.card := Finset.card_erase_add_one hm
    have hpos := hc {m} (by simpa using hm) (by simp)
    have wpos := hi {m} (by simpa using hm) (by simp)
    simp only [Finset.card_singleton] at hpos wpos
    have ha := packing r sym (h-1) w A (by
      intro C hC hpair
      have he (x) (hx : x ∈ C) := Finset.mem_filter.mp (hC hx)
      have hnot : m ∉ C := fun hx => Finset.notMem_erase m D (he m hx).1
      have hb := hc (insert m C) (by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hm
        · exact Finset.mem_of_mem_erase (he x hx).1) (by
          intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with rfl | hx <;>
            rcases Finset.mem_insert.mp hy with rfl | hy
          · exact (hxy rfl).elim
          · exact (he y hy).2
          · exact sym _ _ (he x hx).2
          · exact hpair hx hy hxy)
      rw [Finset.card_insert_of_notMem hnot] at hb
      omega) (fun C hC => hi C (fun x hx => Finset.mem_of_mem_erase (Finset.mem_filter.mp (hC hx)).1))
    have hb := packing r sym h (w-1) B (fun C hC => hc C (fun x hx => Finset.mem_of_mem_erase (Finset.mem_filter.mp (hC hx)).1)) (by
      intro C hC hpair
      have he (x) (hx : x ∈ C) := Finset.mem_filter.mp (hC hx)
      have hnot : m ∉ C := fun hx => Finset.notMem_erase m D (he m hx).1
      have hz := hi (insert m C) (by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hm
        · exact Finset.mem_of_mem_erase (he x hx).1) (by
          intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with rfl | hx <;>
            rcases Finset.mem_insert.mp hy with rfl | hy
          · exact (hxy rfl).elim
          · exact (he y hy).2
          · exact fun hr => (he x hx).2 (sym _ _ hr)
          · exact hpair hx hy hxy)
      rw [Finset.card_insert_of_notMem hnot] at hz
      omega)
    rw [show h-1+w+1 = h+w by omega] at ha
    rw [show h+(w-1)+1 = h+w by omega] at hb
    rw [pow_succ]
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
termination_by h+w

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H3_R1_H1_R2.H1 := by
  classical
  intro inc dec c hc hp
  obtain ⟨h, hh⟩ := inc c hc hp
  obtain ⟨w, hw⟩ := dec c hc hp
  refine ⟨2 ^ (h+w+1), ?_⟩
  intro t S a b u ha hs hsub hprime he C hC chain
  specialize hh t S ha hs hsub hprime he
  specialize hw t S ha hs hsub hprime he
  let d (p : ℕ) := orderOf (2 : ZMod p)
  have witnesses (n : ℕ) (hn : n ∈ C) := Finset.mem_image.mp (hC hn)
  let f (n : ℕ) := if hn : n ∈ C then (witnesses n hn).choose else 0
  have spec (n : ℕ) (hn : n ∈ C) := (witnesses n hn).choose_spec
  have inv (n : ℕ) (hn : n ∈ C) : d (f n) = n := by
    simp only [f, dif_pos hn]
    exact (spec n hn).2
  let P := C.image f
  have hcard : P.card = C.card :=
    Finset.card_image_of_injOn (fun x hx y hy hxy => by
      simpa [inv x hx, inv y hy] using congrArg d hxy)
  have member (p : ℕ) (hp : p ∈ P) : d p ∈ C ∧ f (d p) = p := by
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hp
    simp [inv n hn, hn]
  have allowed (p : ℕ) (hp : p ∈ P) := (spec (d p) (member p hp).1).1
  let r (x y : ℕ) := (x < y ∧ d x ∣ d y) ∨ (y < x ∧ d y ∣ d x)
  have comp {x y : ℕ} (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ y) :
      d x ≠ d y ∧ (d x ∣ d y ∨ d y ∣ d x) := by
    have hd : d x ≠ d y := fun h => hne (by
      simpa only [(member x hx).2, (member y hy).2] using congrArg f h)
    exact ⟨hd, chain (member x hx).1 (member y hy).1 hd⟩
  have bound := packing r (fun _ _ hr => Or.symm hr) h w P (by
    intro T hT pair
    apply hh T
    · intro p hp
      rw [← (member p (hT hp)).2]
      simpa [f, (member p (hT hp)).1] using allowed p (hT hp) 
    · intro x hx y hy hxy
      have hd := comp (hT hx) (hT hy) hxy.ne
      exact ⟨hd.1, ((pair hx hy hxy.ne).resolve_right
        (fun h => (Nat.not_lt_of_ge hxy.le) h.1)).2⟩) (by
    intro T hT pair
    apply hw T
    · intro p hp
      rw [← (member p (hT hp)).2]
      simpa [f, (member p (hT hp)).1] using allowed p (hT hp)
    · intro x hx y hy hxy
      have hd := comp (hT hx) (hT hy) hxy.ne
      have hn := pair hx hy hxy.ne
      exact ⟨hd.1, hd.2.resolve_left (fun h => hn (Or.inl ⟨hxy, h⟩))⟩)
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H3_R1_H1_R2_H1_R1
