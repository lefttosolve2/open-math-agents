import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R16_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H1_R1_H2_R1_H2_R2

-- A supported prime occurs only once on the right of the product identity.
def H1 : Prop :=
  ∀ (m u : ℕ) (S : Finset ℕ), 0 < m →
    (∀ p ∈ S, p.Prime ∧ ¬p ∣ m) →
    u * (∏ p ∈ S, (1+p)) = m * ∏ p ∈ S, p →
    ∀ q ∈ S, ∀ x ∈ S, ∀ y ∈ S, q ∣ x+1 → q ∣ y+1 → x = y

-- A uniformly bounded height function for increasing divisibility chains.
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^7 →
    ∃ K : ℕ, ∀ a : ℕ, 5 ≤ a →
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      ∀ S : Finset ℕ, 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬p∣b) →
        u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
          ∃ level : ℕ → Fin K, ∀ q ∈ S, ∀ p ∈ S, q < p → q ∣ p+1 → level q < level p

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H1_R1_H2_R1.H2 := by
  classical
  intro hu hh c hc hm hn
  obtain ⟨K, hK⟩ := hh c hc hm hn
  refine ⟨K, ?_⟩
  intro a ha
  dsimp only
  intro S hs hsub hp he r hr
  obtain ⟨level, hlevel⟩ := hK a ha S hs hsub hp he
  let b := 2^a*c
  have hcpos : 0 < c := by obtain ⟨k,hk⟩ := hc; omega
  have hb : 0 < b := by dsimp [b]; positivity
  have cop (p : ℕ) (h : p ∈ S) : p.Prime ∧ ¬p ∣ 2*b := by
    refine ⟨(hp p h).1, fun hd => ?_⟩
    rcases (hp p h).1.dvd_mul.mp hd with htwo | hbad
    · have := Nat.le_of_dvd (by decide : 0 < 2) htwo
      have := (Finset.mem_Icc.mp (hsub h)).1
      omega
    · exact (hp p h).2 hbad
  have uniq := hu (2*b) _ S (by positivity) cop he
  let E := fun q p : ℕ => q ∈ S ∧ p ∈ S ∧ q < p ∧ q ∣ p+1
  have det : Relator.RightUnique E := by
    intro q x y hx hy
    exact uniq q hx.1 x hx.2.1 y hy.2.1 hx.2.2.2 hy.2.2.2
  have convertPath {p : ℕ} (h : Relation.ReflTransGen
      (fun q p : ℕ => p ∈ S ∧ q < p ∧ q ∣ p+1) r p) :
      p ∈ S ∧ Relation.ReflTransGen E r p := by
    induction h with
    | refl => exact ⟨hr, .refl⟩
    | tail _ e ih => exact ⟨e.1, ih.2.tail ⟨ih.1,e⟩⟩
  have ordered {x y : ℕ} (h : Relation.ReflTransGen E x y) :
      x = y ∨ level x < level y := by
    induction h with
    | refl => exact Or.inl rfl
    | tail _ e ih =>
      have hlt := hlevel _ e.1 _ e.2.1 e.2.2.1 e.2.2.2
      rcases ih with rfl | hprev
      · exact Or.inr hlt
      · exact Or.inr (lt_trans hprev hlt)
  let T := S.filter (fun p => Relation.ReflTransGen
    (fun q p : ℕ => p ∈ S ∧ q < p ∧ q ∣ p+1) r p)
  have inj : Set.InjOn level (T : Set ℕ) := by
    intro x hx y hy eq
    have px := (convertPath (Finset.mem_filter.mp hx).2).2
    have py := (convertPath (Finset.mem_filter.mp hy).2).2
    rcases Relation.ReflTransGen.total_of_right_unique det px py with h | h
    · rcases ordered h with e | lt
      · exact e
      · simp [eq] at lt
    · rcases ordered h with e | lt
      · exact e.symm
      · simp [eq] at lt
  have eqset : {p ∈ (S : Set ℕ) | Relation.ReflTransGen
      (fun q p : ℕ => p ∈ S ∧ q < p ∧ q ∣ p+1) r p} = (T : Set ℕ) := by
    ext; simp [T]
  rw [eqset, Set.ncard_coe_finset, ← Finset.card_image_of_injOn inj]
  simpa using (Finset.card_le_univ (T.image level))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H1_R1_H2_R1_H2_R2
