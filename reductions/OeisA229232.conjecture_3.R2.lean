import FormalConjectures.OEIS.«229232»

/-!
# A dyadic splice for Sun's cycle conjecture
Credit: @Zihanbubu

Cut a suitable edge of the recursively supplied lower cycle. A strict
majority of well-connected lower labels forces two consecutive good
labels in ANY cyclic order. The second cross edge can avoid all
exceptional endpoints of an upper interval path.
-/

namespace OMA.R_OeisA229232_conjecture_3_R2

/-- More than half the lower labels have more than sqrt(m) distinct
upper neighbors. Equivalently we may forbid any sqrt(m) of them. -/
def H1 : Prop :=
  ∀ n m : ℕ, 64 ≤ n → m = n / 2 →
    ∃ B : Finset (Fin m), 2 * B.card < m ∧
      ∀ x : Fin m, x ∉ B → ∀ E : Finset (Fin n), E.card ≤ Nat.sqrt m →
        ∃ a : Fin n, m ≤ a.val ∧ a ∉ E ∧ (2 * (x.val+1) * (a.val+1) + 1).Prime

/-- From each prescribed upper label a spanning path in the upper
interval can end at any but at most sqrt(m) exceptional labels.
The unused prefix of the permutation is just padding. -/
def H2 : Prop :=
  ∀ n m : ℕ, 64 ≤ n → m = n / 2 → ∀ a : Fin n, m ≤ a.val →
    ∃ E : Finset (Fin n), E.card ≤ Nat.sqrt m ∧
      ∀ b : Fin n, m ≤ b.val → b ∉ E →
        ∃ τ : Equiv.Perm (Fin n),
          (∀ i : Fin n, m ≤ i.val → m ≤ (τ i).val) ∧
          (∀ i : Fin n, i.val = m → τ i = a) ∧
          (∀ i : Fin n, i.val + 1 = n → τ i = b) ∧
          ∀ i j : Fin n, m ≤ i.val → j.val = i.val + 1 →
            (2 * ((τ i).val + 1) * ((τ j).val + 1) + 1).Prime

/-- Finite seeds for the halving induction. -/
def H3 : Prop :=
  ∀ n : ℕ, ∀ hn : 0 < n, n ≠ 4 → n < 64 →
    ∃ π : Equiv.Perm (Fin n), ∀ i : Fin n,
      (2 * ((π i).val + 1) * ((π ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩).val + 1) + 1).Prime

lemma adjacent {m : ℕ} (B : Finset (Fin m)) (h : 2 * B.card < m)
    (π σ : Equiv.Perm (Fin m)) : ∃ i, π i ∉ B ∧ π (σ i) ∉ B := by
  let D := B.image π.symm
  have hD : D.card ≤ B.card := Finset.card_image_le
  have hS : (D.image σ.symm).card ≤ D.card := Finset.card_image_le
  have hu := Finset.card_union_le D (D.image σ.symm)
  have hl : (D ∪ D.image σ.symm).card < (Finset.univ : Finset (Fin m)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hl
  refine ⟨i, fun he => hi (Finset.mem_union_left _ ?_), fun he => hi (Finset.mem_union_right _ ?_)⟩
  · exact Finset.mem_image.mpr ⟨π i, he, π.symm_apply_apply _⟩
  · exact Finset.mem_image.mpr ⟨σ i, Finset.mem_image.mpr
      ⟨π (σ i), he, π.symm_apply_apply _⟩, σ.symm_apply_apply _⟩

lemma cut {m : ℕ} (hm : 1 < m) (B : Finset (Fin m)) (h : 2 * B.card < m)
    (π : Equiv.Perm (Fin m))
    (cycle : ∀ i : Fin m, (2 * ((π i).val + 1) *
      ((π ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩).val + 1) + 1).Prime) :
    ∃ ρ : Equiv.Perm (Fin m),
      ρ ⟨0, by omega⟩ ∉ B ∧ ρ ⟨m-1, by omega⟩ ∉ B ∧
      ∀ i j : Fin m, j.val = i.val + 1 →
        (2 * ((ρ i).val + 1) * ((ρ j).val + 1) + 1).Prime := by
  let _ : NeZero m := ⟨by omega⟩
  let δ : Fin m := ⟨1, hm⟩
  obtain ⟨z, hz, hw⟩ := adjacent B h π (Equiv.addRight δ)
  let ρ := (Equiv.addRight (z + δ)).trans π
  refine ⟨ρ, ?_, ?_, ?_⟩
  · change π (0 + (z + δ)) ∉ B
    rw [zero_add]; exact hw
  · change π ((⟨m-1, by omega⟩ : Fin m) + (z + δ)) ∉ B
    have hv : (⟨m-1, by omega⟩ : Fin m) + δ = 0 := by
      apply Fin.ext
      rw [Fin.val_add]
      change (m - 1 + 1) % m = 0
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    rw [add_comm z δ, ← add_assoc, hv, zero_add]; exact hz
  · intro i j hij
    have hji : j = i + δ := by
      apply Fin.ext
      rw [Fin.val_add]
      change j.val = (i.val + 1) % m
      rw [← hij, Nat.mod_eq_of_lt j.isLt]
    let w := i + (z + δ)
    have he : j + (z + δ) = (⟨(w.val+1)%m, Nat.mod_lt _ (by omega)⟩ : Fin m) := by
      rw [hji, add_right_comm i δ]
      exact Fin.ext (Fin.val_add w δ)
    change (2 * ((π w).val+1) * ((π (j + (z+δ))).val+1) + 1).Prime
    rw [he]; exact cycle w

lemma splice {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hmn : m < n)
    (ρ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n))
    (upper : ∀ i : Fin n, m ≤ i.val → m ≤ (τ i).val)
    (lo : ∀ i j : Fin m, j.val = i.val + 1 →
      (2 * ((ρ i).val + 1) * ((ρ j).val + 1) + 1).Prime)
    (hi : ∀ i j : Fin n, m ≤ i.val → j.val = i.val + 1 →
      (2 * ((τ i).val + 1) * ((τ j).val + 1) + 1).Prime)
    (bridge : (2 * ((ρ ⟨m-1, by omega⟩).val+1) * ((τ ⟨m,hmn⟩).val+1) + 1).Prime)
    (wrap : (2 * ((ρ ⟨0,hm⟩).val+1) * ((τ ⟨n-1,by omega⟩).val+1) + 1).Prime) :
    ∃ π : Equiv.Perm (Fin n), ∀ i : Fin n,
      (2 * ((π i).val + 1) * ((π ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩).val + 1) + 1).Prime := by
  let f := fun i : Fin n => if h : i.val < m then
    (ρ ⟨i.val,h⟩).castLE hmn.le else τ i
  have inj : Function.Injective f := by
    intro i j he
    unfold f at he
    split at he <;> split at he
    · rename_i h₁ h₂
      have e : ρ ⟨i.val,h₁⟩ = ρ ⟨j.val,h₂⟩ := Fin.ext (congrArg (@Fin.val n) he)
      have v := congrArg (@Fin.val m) (ρ.injective e)
      exact Fin.ext v
    · have hx := upper j (by omega)
      rw [← he] at hx
      exact absurd hx (not_le.mpr (Fin.isLt _ : (ρ ⟨i.val,by omega⟩).val < m))
    · have hx := upper i (by omega)
      rw [he] at hx
      exact absurd hx (not_le.mpr (Fin.isLt _ : (ρ ⟨j.val,by omega⟩).val < m))
    · exact τ.injective he
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), ?_⟩
  intro i
  let j : Fin n := ⟨(i.val+1)%n, Nat.mod_lt _ hn⟩
  change (2 * ((f i).val+1) * ((f j).val+1) + 1).Prime
  by_cases h : i.val + 1 < n
  · have hj : j.val = i.val + 1 := Nat.mod_eq_of_lt h
    by_cases hu : i.val < m
    · by_cases hv : j.val < m
      · unfold f; rw [dif_pos hu, dif_pos hv]
        exact lo ⟨i.val,hu⟩ ⟨j.val,hv⟩ hj
      · have eq : j = ⟨m,hmn⟩ := Fin.ext (show j.val = m by omega)
        unfold f; rw [dif_pos hu, dif_neg hv, eq]
        have e : (⟨i.val,hu⟩ : Fin m) = ⟨m-1,by omega⟩ := Fin.ext (show i.val = m-1 by omega)
        rw [e]; exact bridge
    · unfold f; rw [dif_neg hu, dif_neg (by omega : ¬ j.val < m)]
      exact hi i j (by omega) hj
  · have e : i.val + 1 = n := by omega
    have hj : j.val = 0 := by change (i.val+1)%n = 0; rw [e,Nat.mod_self]
    unfold f; rw [dif_neg (by omega : ¬ i.val < m), dif_pos (by omega : j.val < m)]
    have ei : i = ⟨n-1,by omega⟩ := Fin.ext (show i.val = n-1 by omega)
    have ej : (⟨j.val,by omega⟩ : Fin m) = ⟨0,hm⟩ := Fin.ext hj
    rw [ej, ei, mul_right_comm]; exact wrap

theorem main : H1 → H2 → H3 → type_of% @OeisA229232.conjecture_3 := by
  intro cross paths seeds n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hne
    by_cases h : n < 64
    · exact seeds n hn hne h
    let m := n / 2
    have hm : 1 < m := by unfold m; omega
    have hmn : m < n := by unfold m; omega
    obtain ⟨π, cycle⟩ := ih m hmn (by omega) (by unfold m; omega)
    obtain ⟨B,hB,good⟩ := cross n m (by omega) rfl
    obtain ⟨ρ,hfst,hlast,lo⟩ := cut hm B hB π cycle
    obtain ⟨a,ha,_,hae⟩ := good _ hlast ∅ (by simp)
    obtain ⟨E,hE,ends⟩ := paths n m (by omega) rfl a ha
    obtain ⟨b,hb,hbe,hbf⟩ := good _ hfst E hE
    obtain ⟨τ,upper,first,last,hi⟩ := ends b hb hbe
    apply splice hn (by omega : 0 < m) hmn ρ τ upper lo hi
    · rw [first _ rfl]; exact hae
    · rw [last _ (by simp [Nat.sub_add_cancel hn])]; exact hbf

end OMA.R_OeisA229232_conjecture_3_R2
