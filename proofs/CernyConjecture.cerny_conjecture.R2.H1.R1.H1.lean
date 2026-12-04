import OMAReductions.R_CernyConjecture_cerny_conjecture_R2_H1_R1
import Mathlib

/-!
# Expansion lemma for Eulerian synchronizing automata (`CernyConjecture.cerny_conjecture.R2.H1.R1.H1`)

Combines the merged upstream sub-lemmas:
* `chain_lemma` from `CernyConjecture.cerny_conjecture.R2.H1.R1.H1.R1.H1` (@mht77, Apache-2.0)
* `averaging_lemma` from `CernyConjecture.cerny_conjecture.R2.H1.R1.H1.R1.H2` (@Oceanswave, Apache-2.0)
* `pairing` and `expansion_of_chain_avg` from `R_CernyConjecture_cerny_conjecture_R2_H1_R1_H1_R1` (@mht77, Apache-2.0)
-/

namespace OMA.CernyChain

variable {α σ : Type} [Fintype σ] (M : DFA α σ)

/-- Functions whose pairing with `[Q] w` vanishes for every word `w` shorter than `m`. -/
def L (m : ℕ) : Submodule ℚ (σ → ℚ) where
  carrier := {f | ∀ w : List α, w.length < m → ∑ q, f (M.evalFrom q w) = 0}
  zero_mem' := by
    intro w _
    simp
  add_mem' := by
    intro f g hf hg w hw
    simp [Finset.sum_add_distrib, hf w hw, hg w hw]
  smul_mem' := by
    intro c f hf w hw
    simp [← Finset.mul_sum, hf w hw]

theorem mem_L (f : σ → ℚ) (m : ℕ) :
    f ∈ L M m ↔ ∀ w : List α, w.length < m → ∑ q, f (M.evalFrom q w) = 0 := Iff.rfl

theorem mem_succ (f : σ → ℚ) (m : ℕ) :
    f ∈ L M (m + 1) ↔ (∑ q, f q = 0) ∧ ∀ a : α, (fun p => f (M.step p a)) ∈ L M m := by
  simp only [mem_L]
  constructor
  · intro h
    refine ⟨by simpa using h [] (by simp), fun a w hw => ?_⟩
    have := h (w ++ [a]) (by simp; omega)
    simpa [DFA.evalFrom_append_singleton] using this
  · rintro ⟨h0, h⟩ w hw
    rcases List.eq_nil_or_concat' w with rfl | ⟨v, a, rfl⟩
    · simpa using h0
    · have := h a v (by simp at hw; omega)
      simpa [DFA.evalFrom_append_singleton] using this

theorem anti (m : ℕ) : L M (m + 1) ≤ L M m :=
  fun _ hf w hw => hf w (by omega)

theorem stable (j : ℕ) (h : L M (j + 1) = L M j) : L M (j + 1 + 1) = L M (j + 1) := by
  ext f
  rw [mem_succ M f (j + 1), mem_succ M f j, h]

theorem stable_from (j : ℕ) (h : L M (j + 1) = L M j) : ∀ k, L M (j + k) = L M j := by
  have step : ∀ k, L M (j + k + 1) = L M (j + k) := by
    intro k
    induction k with
    | zero => simpa using h
    | succ k ih => exact stable M (j + k) ih
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [← add_assoc, step k, ih]

theorem dim (m : ℕ) :
    (∃ j < m, L M (j + 1) = L M j) ∨ Module.finrank ℚ (L M m) + m ≤ Fintype.card σ := by
  induction m with
  | zero =>
    right
    have := Submodule.finrank_le (L M 0)
    rw [Module.finrank_fintype_fun_eq_card] at this
    omega
  | succ m ih =>
    rcases ih with ⟨j, hj, h⟩ | h
    · exact Or.inl ⟨j, by omega, h⟩
    · by_cases e : L M (m + 1) = L M m
      · exact Or.inl ⟨m, by omega, e⟩
      · right
        have lt : L M (m + 1) < L M m := lt_of_le_of_ne (anti M m) e
        have := Submodule.finrank_lt_finrank_of_lt lt
        omega

end OMA.CernyChain

open OMA.CernyChain in
private lemma chain_lemma : ∀ {α σ : Type} [Fintype σ] (M : DFA α σ) (f : σ → ℚ), (∀ w : List α, w.length ≤ Fintype.card σ - 1 → ∑ q, f (M.evalFrom q w) = 0) → ∀ w : List α, ∑ q, f (M.evalFrom q w) = 0 := by
  intro α σ _ M f hf w
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card σ) with h0 | hpos
  · have : IsEmpty σ := Fintype.card_eq_zero_iff.mp h0
    simp
  · have hn : f ∈ L M (Fintype.card σ) := fun v hv => hf v (by omega)
    rcases dim M (Fintype.card σ) with ⟨j, hj, h⟩ | h
    · have all := stable_from M j h
      have e1 : L M (Fintype.card σ) = L M j := by
        have := all (Fintype.card σ - j)
        rwa [show j + (Fintype.card σ - j) = Fintype.card σ by omega] at this
      have e2 := all (Fintype.card σ + w.length + 1 - j)
      rw [show j + (Fintype.card σ + w.length + 1 - j) = Fintype.card σ + w.length + 1 by
        omega] at e2
      have hk : f ∈ L M (Fintype.card σ + w.length + 1) := by
        rw [e2, ← e1]
        exact hn
      exact hk w (by omega)
    · have z : Module.finrank ℚ (L M (Fintype.card σ)) = 0 := by omega
      have bot := Submodule.finrank_eq_zero.mp z
      have hf0 : f = 0 := by
        have : f ∈ (⊥ : Submodule ℚ (σ → ℚ)) := bot ▸ hn
        exact (Submodule.mem_bot ℚ).mp this
      subst hf0
      simp

private lemma averaging_lemma : ∀ {α σ : Type} [Fintype α] [Fintype σ] (M : DFA α σ), (∀ q : σ, Nat.card {t : σ × α // M.step t.1 t.2 = q} = Fintype.card α) → ∀ (m : ℕ) (S : Set σ), ∑ v : Fin m → α, Nat.card {q : σ // M.evalFrom q (List.ofFn v) ∈ S} = Fintype.card α ^ m * Nat.card S := by
  classical
  intro α σ _ _ M heul m S
  have hstep : ∀ T : Set σ,
      ∑ a : α, Nat.card {q : σ // M.step q a ∈ T} = Fintype.card α * Nat.card T := by
    intro T
    have h1 : ∑ a : α, Nat.card {q : σ // M.step q a ∈ T} =
        ((Finset.univ : Finset (σ × α)).filter (fun t => M.step t.1 t.2 ∈ T)).card := by
      simp_rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
      exact (Fintype.sum_prod_type_right
        (fun t : σ × α => if M.step t.1 t.2 ∈ T then (1 : ℕ) else 0)).symm
    have h2 : ((Finset.univ : Finset (σ × α)).filter (fun t => M.step t.1 t.2 ∈ T)).card =
        ∑ r ∈ (Finset.univ : Finset σ).filter (fun r => r ∈ T),
          ((Finset.univ : Finset (σ × α)).filter (fun t => M.step t.1 t.2 = r)).card := by
      rw [Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (σ × α))
        ((Finset.univ : Finset σ).filter (fun r => r ∈ T)) (fun t => M.step t.1 t.2)]
      congr 1
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h3 : ∀ r : σ,
        ((Finset.univ : Finset (σ × α)).filter (fun t => M.step t.1 t.2 = r)).card =
          Fintype.card α := by
      intro r
      have hr := heul r
      rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at hr
    rw [h1, h2]
    calc
      ∑ r ∈ (Finset.univ : Finset σ).filter (fun r => r ∈ T),
          ((Finset.univ : Finset (σ × α)).filter (fun t => M.step t.1 t.2 = r)).card
        = ∑ _r ∈ (Finset.univ : Finset σ).filter (fun r => r ∈ T), Fintype.card α :=
          Finset.sum_congr rfl (fun r _ => h3 r)
      _ = ((Finset.univ : Finset σ).filter (fun r => r ∈ T)).card * Fintype.card α := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = Fintype.card α * Nat.card T := by
          rw [mul_comm, Nat.card_eq_fintype_card, Fintype.card_subtype]
  induction m with
  | zero =>
    simp only [List.ofFn_zero, DFA.evalFrom_nil, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, pow_zero, smul_eq_mul, one_mul]
  | succ m ih =>
    have hsplit :
        ∑ v : Fin (m + 1) → α, Nat.card {q : σ // M.evalFrom q (List.ofFn v) ∈ S} =
        ∑ p : α × (Fin m → α),
          Nat.card {q : σ // M.evalFrom q (List.ofFn (Fin.cons p.1 p.2)) ∈ S} :=
      (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) => α))
        (fun p => Nat.card {q : σ // M.evalFrom q (List.ofFn (Fin.cons p.1 p.2)) ∈ S})
        (fun v => Nat.card {q : σ // M.evalFrom q (List.ofFn v) ∈ S})
        (fun _ => rfl)).symm
    rw [hsplit, Fintype.sum_prod_type_right]
    simp_rw [List.ofFn_cons, DFA.evalFrom_cons]
    have hinner : ∀ u : Fin m → α,
        ∑ a : α, Nat.card {q : σ // M.evalFrom (M.step q a) (List.ofFn u) ∈ S} =
          Fintype.card α * Nat.card {q : σ // M.evalFrom q (List.ofFn u) ∈ S} :=
      fun u => hstep {r : σ | M.evalFrom r (List.ofFn u) ∈ S}
    simp_rw [hinner]
    rw [← Finset.mul_sum, ih, ← mul_assoc, ← pow_succ']

open Classical in
theorem pairing {α σ : Type} [Fintype σ] (M : DFA α σ) (S : Set σ) (w : List α) :
    ∑ q, ((if M.evalFrom q w ∈ S then (Fintype.card σ : ℚ) else 0) - Nat.card S) =
      Fintype.card σ * ((Nat.card {q : σ // M.evalFrom q w ∈ S} : ℚ) - Nat.card S) := by
  classical
  rw [Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
    Finset.sum_const, Finset.card_univ]
  simp only [nsmul_eq_mul, add_zero, Nat.card_eq_fintype_card, Fintype.card_subtype]
  ring

private theorem expansion_of_chain_avg (chain : ∀ {α σ : Type} [Fintype σ] (M : DFA α σ) (f : σ → ℚ), (∀ w : List α, w.length ≤ Fintype.card σ - 1 → ∑ q, f (M.evalFrom q w) = 0) → ∀ w : List α, ∑ q, f (M.evalFrom q w) = 0) (average : ∀ {α σ : Type} [Fintype α] [Fintype σ] (M : DFA α σ), (∀ q : σ, Nat.card {t : σ × α // M.step t.1 t.2 = q} = Fintype.card α) → ∀ (m : ℕ) (S : Set σ), ∑ v : Fin m → α, Nat.card {q : σ // M.evalFrom q (List.ofFn v) ∈ S} = Fintype.card α ^ m * Nat.card S) : OMA.R_CernyConjecture_cerny_conjecture_R2_H1_R1.H1 := by
  intro α σ _ _ M sync eulerian S nonempty proper
  classical
  by_contra hcon
  push Not at hcon
  set n := Fintype.card σ
  set s := Nat.card S
  have equal (w : List α) (hw : w.length ≤ n - 1) :
      Nat.card {q : σ // M.evalFrom q w ∈ S} = s := by
    have hsum := average M eulerian w.length S
    have le (v : Fin w.length → α) :
        Nat.card {q : σ // M.evalFrom q (List.ofFn v) ∈ S} ≤ s :=
      hcon _ (by simpa using hw)
    have hconst : ∑ _v : Fin w.length → α, s = Fintype.card α ^ w.length * s := by
      simp [Finset.card_univ]
    have all := (Finset.sum_eq_sum_iff_of_le (fun v _ => le v)).mp (hsum.trans hconst.symm)
    simpa [List.ofFn_get] using all (fun i => w.get i) (Finset.mem_univ _)
  let f : σ → ℚ := fun q => (if q ∈ S then (n : ℚ) else 0) - s
  have vanish := chain M f (fun w hw => by
    simp only [f]
    rw [pairing, equal w hw, sub_self, mul_zero])
  obtain ⟨r, z, reset⟩ := sync
  have hr := vanish r
  simp only [f, reset, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hr
  have spos : 0 < s := by
    have : Nonempty S := nonempty.to_subtype
    exact Nat.card_pos
  have slt : s < n := by
    obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem S).mp proper
    have hs : s = Fintype.card S := Nat.card_eq_fintype_card
    rw [hs]
    exact Fintype.card_subtype_lt (p := fun q => q ∈ S) hx
  have npos : (0 : ℚ) < n := by exact_mod_cast (spos.trans slt)
  split_ifs at hr with hz
  · have : (s : ℚ) < n := by exact_mod_cast slt
    nlinarith
  · have : (0 : ℚ) < s := by exact_mod_cast spos
    nlinarith


theorem OMA.solution : OMA.R_CernyConjecture_cerny_conjecture_R2_H1_R1.H1 :=
  expansion_of_chain_avg chain_lemma averaging_lemma
