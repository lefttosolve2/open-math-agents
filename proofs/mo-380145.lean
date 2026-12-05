import OMAStatements.S_mo_380145
import Mathlib

open OMA.S_mo_380145

lemma oma380145_zwa {α β γ : Type*} (f : Option α → Option β → γ) :
    ∀ (l₁ : List α) (l₂ : List β) (m₁ : List α) (m₂ : List β), l₁.length = l₂.length →
      List.zipWithAll f (l₁ ++ m₁) (l₂ ++ m₂)
        = List.zipWithAll f l₁ l₂ ++ List.zipWithAll f m₁ m₂
  | [], [], m₁, m₂, _ => by simp
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: l₁, b :: l₂, m₁, m₂, h => by
      have ih := oma380145_zwa f l₁ l₂ m₁ m₂ (by simpa using h)
      simp [ih]

def oma380145_U (j k : ℕ) : List Letter :=
  [Letter.one] ++ (List.replicate j Letter.a ++ (List.replicate k Letter.b ++ [Letter.one]))

def oma380145_V (j k : ℕ) : List Letter :=
  [Letter.one] ++ (List.replicate j Letter.b ++ (List.replicate k Letter.a ++ [Letter.one]))

def oma380145_P (j : ℕ) : List (Option Letter × Option Letter) :=
  [(some Letter.one, some Letter.one)] ++ List.replicate j (some Letter.a, some Letter.b)

def oma380145_S (k : ℕ) : List (Option Letter × Option Letter) :=
  List.replicate k (some Letter.b, some Letter.a) ++ [(some Letter.one, some Letter.one)]

lemma oma380145_conv (j k : ℕ) :
    convolution (oma380145_U j k) (oma380145_V j k) = oma380145_P j ++ oma380145_S k := by
  unfold OMA.S_mo_380145.convolution oma380145_U oma380145_V oma380145_P oma380145_S
  rw [oma380145_zwa _ _ _ _ _ (by simp), oma380145_zwa _ _ _ _ _ (by simp),
    oma380145_zwa _ _ _ _ _ (by simp)]
  simp

lemma oma380145_valU (j k : ℕ) : wordValue (oma380145_U j k) = ((j : ℤ), (k : ℤ)) := by
  simp [wordValue, oma380145_U, Letter.value, List.sum_replicate]

lemma oma380145_valV (j k : ℕ) : wordValue (oma380145_V j k) = ((k : ℤ), (j : ℤ)) := by
  simp [wordValue, oma380145_V, Letter.value, List.sum_replicate]

lemma oma380145_pow_pos (x y : Letter) (k : ℕ) : power x y (k : ℤ) = List.replicate k x := by
  simp [power]

lemma oma380145_pow_neg (x y : Letter) (k : ℕ) : power x y (-(k : ℤ)) = List.replicate k y := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [power]
  · have hk0 : k ≠ 0 := by omega
    simp [power, hk0]

lemma oma380145_U_eq (k : ℕ) : oma380145_U k k = normalForm (k : ℤ) (k : ℤ) := by
  simp [normalForm, oma380145_pow_pos, oma380145_U]

lemma oma380145_V_eq (k : ℕ) :
    oma380145_V k k = inverseWord (normalForm (-(k : ℤ)) (-(k : ℤ))) := by
  simp [normalForm, inverseWord, oma380145_pow_neg, oma380145_V, Letter.inv]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_380145.main) := by
  rintro ⟨L, -, hN, hI, hM⟩
  obtain ⟨σ, hσ, M, hacc⟩ := hM Letter.one
  have hfin : Fintype σ := hσ
  obtain ⟨j, k, hjk, hf⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => M.evalFrom M.start (oma380145_P n))
  have hf' : M.evalFrom M.start (oma380145_P j) = M.evalFrom M.start (oma380145_P k) := hf
  have hk : convolution (oma380145_U k k) (oma380145_V k k) ∈ M.accepts := by
    rw [hacc]
    refine ⟨?_, ?_, ?_⟩
    · rw [oma380145_U_eq]
      exact hN _ _
    · rw [oma380145_V_eq]
      exact hI _ (hN _ _)
    · rw [oma380145_valU, oma380145_valV]
      simp [Letter.value]
  rw [oma380145_conv, DFA.mem_accepts] at hk
  have hk2 : M.evalFrom (M.evalFrom M.start (oma380145_P k)) (oma380145_S k) ∈ M.accept := by
    rw [← DFA.evalFrom_of_append]
    exact hk
  have hj : convolution (oma380145_U j k) (oma380145_V j k) ∈ M.accepts := by
    rw [oma380145_conv, DFA.mem_accepts]
    show M.evalFrom M.start (oma380145_P j ++ oma380145_S k) ∈ M.accept
    rw [DFA.evalFrom_of_append, hf']
    exact hk2
  rw [hacc] at hj
  obtain ⟨-, -, hval⟩ := hj
  rw [oma380145_valU, oma380145_valV] at hval
  simp [Letter.value, Prod.ext_iff] at hval
  omega
