import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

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
      let T := S.filter (fun p =>
        (p ∣ 2 ^ (2*t+1) + 1 - 2 ^ (t+1) ∧ 1 + p = 2 * ordCompl[2] (1 + p)) ∧
        let q := ordCompl[2] (1 + p)
        q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1)
      ∀ P ⊆ T, (∀ p ∈ P, ¬ 2 ^ (t+1) ∣ 1 + ordCompl[2] (1+p)) →
      (∀ p ∈ P, ∀ q ∈ P, p < q →
        orderOf (2 : ZMod p) ∣ orderOf (2 : ZMod q) ∧
        orderOf (2 : ZMod p) ≠ orderOf (2 : ZMod q)) → P.card ≤ K

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ t : ℕ, ∀ S : Finset ℕ,
      let a := 4*t+2
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      let T := S.filter (fun p =>
        (p ∣ 2 ^ (2*t+1) + 1 - 2 ^ (t+1) ∧ 1 + p = 2 * ordCompl[2] (1 + p)) ∧
        let q := ordCompl[2] (1 + p)
        q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1)
      ∀ P ⊆ T, (∀ p ∈ P, ¬ 2 ^ (t+1) ∣ 1 + ordCompl[2] (1+p)) →
      (∀ p ∈ P, ∀ q ∈ P, p < q →
        orderOf (2 : ZMod q) ∣ orderOf (2 : ZMod p) ∧
        orderOf (2 : ZMod q) ≠ orderOf (2 : ZMod p)) → P.card ≤ K

lemma monotone_cover (D : Finset ℕ) (f : ℕ → ℕ) (hf : Set.InjOn f D) (A B : ℕ)
    (up : ∀ C ⊆ D, (∀ x ∈ C, ∀ y ∈ C, x < y → f x < f y) → C.card ≤ A)
    (down : ∀ C ⊆ D, (∀ x ∈ C, ∀ y ∈ C, x < y → f y < f x) → C.card ≤ B) :
    D.card ≤ (A+1)*B := by
  classical
  let valid (z : ℕ) (C : Finset ℕ) : Prop :=
    (∀ x ∈ C, x ≤ z ∧ f x ≤ f z) ∧ (∀ x ∈ C, ∀ y ∈ C, x < y → f x < f y)
  let chains (z : ℕ) := D.powerset.filter (valid z)
  let rank (z : ℕ) := (chains z).sup Finset.card
  have best (z : ℕ) : ∃ C ∈ chains z, rank z = C.card := by
    apply Finset.exists_mem_eq_sup
    exact ⟨∅, by simp [chains, valid]⟩
  have rises {x y : ℕ} (hy : y ∈ D) (h : x < y) (hh : f x < f y) :
      rank x < rank y := by
    obtain ⟨C, hm, he⟩ := best x
    obtain ⟨hs, hd, hC⟩ := Finset.mem_filter.mp hm
    have hn : y ∉ C := fun m => (Nat.not_le_of_lt h) (hd y m).1
    have hm' : insert y C ∈ chains y := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset hy (Finset.mem_powerset.mp hs)), ?_, ?_⟩
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact ⟨le_rfl, le_rfl⟩
        · exact ⟨(hd v hv).1.trans h.le, (hd v hv).2.trans hh.le⟩
      · intro v hv w hw hvw
        rcases Finset.mem_insert.mp hw with rfl | hwC
        · rcases Finset.mem_insert.mp hv with rfl | hv
          · omega
          · exact lt_of_le_of_lt (hd v hv).2 hh
        · rcases Finset.mem_insert.mp hv with rfl | hv
          · have := (hd w hwC).1
            omega
          · exact hC v hv w hwC hvw
    have hle : (insert y C).card ≤ rank y := Finset.le_sup hm'
    rw [Finset.card_insert_of_notMem hn] at hle
    omega
  have range_bound (x : ℕ) : rank x ∈ Finset.range (A+1) := by
    obtain ⟨C, hm, he⟩ := best x
    obtain ⟨hs, _, hC⟩ := Finset.mem_filter.mp hm
    have := up C (Finset.mem_powerset.mp hs) hC
    exact Finset.mem_range.mpr (by omega)
  calc
    D.card = ∑ i ∈ Finset.range (A+1), (D.filter (fun x => rank x = i)).card :=
      Finset.card_eq_sum_card_fiberwise (fun x _ => range_bound x)
    _ ≤ ∑ _i ∈ Finset.range (A+1), B := by
      apply Finset.sum_le_sum
      intro i _
      apply down _ (Finset.filter_subset _ _)
      intro x hx y hy h
      obtain ⟨hxD, hx'⟩ := Finset.mem_filter.mp hx
      obtain ⟨hyD, hy'⟩ := Finset.mem_filter.mp hy
      have hn : f x ≠ f y := fun e => h.ne (hf hxD hyD e)
      by_contra! hh
      have := rises hyD h (lt_of_le_of_ne hh hn)
      omega
    _ = _ := by simp

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  classical
  intro up down c hc hpow
  obtain ⟨A, ha⟩ := up c hc hpow
  obtain ⟨B, hb⟩ := down c hc hpow
  refine ⟨(A+1)*B, ?_⟩
  intro t S a b u hmin hcard hsub hp heq T D hd chain
  let f (d : ℕ) := if h : d ∈ D then (hd d h).2.choose else 0
  have spec (d : ℕ) (h : d ∈ D) : f d ∈ T ∧
      ¬ 2 ^ (t+1) ∣ 1 + ordCompl[2] (1+f d) ∧ orderOf (2 : ZMod (f d)) = 4*d := by
    let good (p : ℕ) := p ∈ T ∧ ¬ 2 ^ (t+1) ∣ 1 + ordCompl[2] (1+p) ∧ orderOf (2 : ZMod p) = 4*d
    change good (f d)
    have e : f d = (hd d h).2.choose := dif_pos h
    exact (congrArg good e).mpr (hd d h).2.choose_spec
  have inj : Set.InjOn f D := by
    intro x hx y hy e
    have h := (spec x hx).2.2
    rw [e, (spec y hy).2.2] at h
    omega
  have ordered {x y : ℕ} (hx : x ∈ D) (hy : y ∈ D) (h : x < y) :
      orderOf (2 : ZMod (f x)) ∣ orderOf (2 : ZMod (f y)) ∧
      orderOf (2 : ZMod (f x)) ≠ orderOf (2 : ZMod (f y)) := by
    have pos : 0 < x := Nat.pos_of_dvd_of_pos (hd x hx).1 (by omega)
    have dv := (chain x hx y hy h.ne).resolve_right (fun e => h.not_ge (Nat.le_of_dvd pos e))
    rw [(spec x hx).2.2, (spec y hy).2.2]
    exact ⟨Nat.mul_dvd_mul_left 4 dv, by omega⟩
  apply monotone_cover D f inj
  · intro C hC mono
    rw [← Finset.card_image_of_injOn (f := f) (inj.mono (show (↑C : Set ℕ) ⊆ ↑D from hC))]
    apply ha t S hmin hcard hsub hp heq
    · intro p h
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
      exact (spec x (hC hx)).1
    · intro p h
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
      exact (spec x (hC hx)).2.1
    · intro p h q hq hpq
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hq
      have hn : x ≠ y := fun e => hpq.ne (congrArg f e)
      apply ordered (hC hx) (hC hy)
      by_contra! hh
      exact hpq.not_ge (mono y hy x hx (lt_of_le_of_ne hh hn.symm)).le
  · intro C hC mono
    rw [← Finset.card_image_of_injOn (f := f) (inj.mono (show (↑C : Set ℕ) ⊆ ↑D from hC))]
    apply hb t S hmin hcard hsub hp heq
    · intro p h
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
      exact (spec x (hC hx)).1
    · intro p h
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
      exact (spec x (hC hx)).2.1
    · intro p h q hq hpq
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hq
      have hn : x ≠ y := fun e => hpq.ne (congrArg f e)
      apply ordered (hC hy) (hC hx)
      by_contra! hh
      exact hpq.not_ge (mono x hx y hy (lt_of_le_of_ne hh hn)).le

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
