import OMAReductions.R_Erdos1206_erdos_1206_parts_i_R2

/-!
# Extracting Sidon sets from sparse pairs of roots

For each collision of cube sums with unequal root sums, mark the pair with
the smaller root sum. Several collisions can mark the same pair. We only
need a linear bound on the number of distinct marked pairs on a dense set.

The smaller root sum cannot come from a diagonal pair, by convexity.
Equal root sums force equal products and hence equal unordered pairs.
Thus an independent set for the marked pairs gives a Sidon set of cubes.
-/

namespace OMA.R_Erdos1206_erdos_1206_parts_i_R2_H2_R1

open Filter

/-- On a positive proportion of roots, a linear number of pairs covers all
collisions in the direction of increasing root sum. -/
def H1 : Prop :=
  ∃ k C : ℕ, 0 < k ∧ ∀ᶠ N : ℕ in atTop, ∃ A : Finset ℕ,
    A ⊆ Finset.Icc 1 N ∧ N ≤ k * A.card ∧ ∃ E : Finset (ℕ × ℕ), E.card ≤ C * A.card ∧
      ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
        a^3 + c^3 = b^3 + d^3 → a+c < b+d → (a,c) ∈ E

/-- A loopless graph with linearly many directed edges has a linear independent set.
For example, one can discard vertices of degree above `4 * C` and greedily
color the remaining graph with `4 * C + 1` colors. -/
def H2 : Prop :=
  ∀ C : ℕ, ∃ m : ℕ, 0 < m ∧ ∀ (A : Finset ℕ) (E : Finset (ℕ × ℕ)),
    E.card ≤ C * A.card → (∀ p ∈ E, p.1 ≠ p.2) →
    ∃ B ⊆ A, A.card ≤ m * B.card ∧ ∀ a ∈ B, ∀ c ∈ B, (a,c) ∉ E

lemma ordered {a b c d : ℕ} (ha : 0 < a)
    (h : a ^ 3 + c ^ 3 = b ^ 3 + d ^ 3) (hs : a + c ≤ b + d)
    (hn : ¬ (a + c < b + d ∧ a ≠ c)) :
    (a = b ∧ c = d) ∨ (a = d ∧ c = b) := by
  have he : b + d = a + c := by
    by_contra ne
    have hac : a = c := by omega
    subst c
    have ht : (a + a) ^ 3 < (b + d) ^ 3 := Nat.pow_lt_pow_left (by omega) (by decide)
    nlinarith [Nat.mul_le_mul_left (3 * (b+d)) (show 2*b*d ≤ b^2+d^2 by nlinarith [sq_nonneg ((b : ℤ)-d)])]
  have hp : a*c = b*d := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 3*(a+c) by omega)
    nlinarith [congrArg (fun x : ℕ => x^3) he, congrArg (fun x : ℕ => 3*x*(b*d)) he]
  have hz : ((a : ℤ)-b)*(a-d) = 0 := by
    have e : (b : ℤ)+d = a+c := by exact_mod_cast he
    have p : (a : ℤ)*c = b*d := by exact_mod_cast hp
    nlinarith [congrArg (fun x : ℤ => x*a) e]
  rcases mul_eq_zero.mp hz with h' | h' <;> omega

theorem main : H1 → H2 → OMA.R_Erdos1206_erdos_1206_parts_i_R2.H2 := by
  rintro ⟨k,C,hk,hA⟩ hg
  obtain ⟨m,hm,gm⟩ := hg C
  refine ⟨k*m, Nat.mul_pos hk hm, ?_⟩
  filter_upwards [hA] with N hN
  obtain ⟨A,ha,hs,E,he,cover⟩ := hN
  obtain ⟨B,hb,ht,hi⟩ := gm A (E.filter fun p => p.1 ≠ p.2)
    ((Finset.card_filter_le _ _).trans he) (fun _ hp => (Finset.mem_filter.mp hp).2)
  refine ⟨B.image (fun x => x^3), Finset.image_mono (fun x : ℕ => x^3) (hb.trans ha), ?_, ?_⟩
  · intro i hi' j hj l hl r hr h
    obtain ⟨a,aa,rfl⟩ := Finset.mem_image.mp hi'
    obtain ⟨b,bb,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨c,cc,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨d,dd,rfl⟩ := Finset.mem_image.mp hr
    rcases le_total (a+c) (b+d) with s | s
    · have t := ordered (Finset.mem_Icc.mp (ha (hb aa))).1 h s (fun u =>
        hi a aa c cc (Finset.mem_filter.mpr ⟨cover a (hb aa) b (hb bb) c (hb cc) d (hb dd) h u.1, u.2⟩))
      rcases t with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
    · have t := ordered (Finset.mem_Icc.mp (ha (hb bb))).1 h.symm s (fun u =>
        hi b bb d dd (Finset.mem_filter.mpr ⟨cover b (hb bb) a (hb aa) d (hb dd) c (hb cc) h.symm u.1, u.2⟩))
      rcases t with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  · rw [Finset.card_image_of_injective _ (by
      intro x y e
      exact Nat.pow_left_injective (by decide : 3 ≠ 0) e), mul_assoc]
    exact hs.trans (Nat.mul_le_mul_left k ht)

end OMA.R_Erdos1206_erdos_1206_parts_i_R2_H2_R1
