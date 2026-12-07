import FormalConjectures.Wikipedia.SnakeInTheBox

/-! Witness: the first nine-dimensional 191-edge snake of Orland, Fagan et al., A census of new
snake-in-the-box records, arXiv:2607.15270, from Math-AI-Caltech/Snake-in-the-Box,
record_snakes.csv.zip, taken from the incumbent proof. Credit: @Deldor14. Also reused from the
incumbent: coding vertices as naturals through testBit, the base-9 numeral N of transitions with g
the running xor, lemmas M, A, v and the walk w, and the le_csSup step with IsPath.length_lt.

New here: one kernel-checked pair check (lemma K) that F (g i xor g j) has at least min (i - j) 2
elements, which gives both injectivity and inducedness; the final goals are closed by grind
instantiating K. -/

open SimpleGraph SnakeInBox symmDiff Walk
def F (a : ℕ) : Finset (Fin 9) := {i | a.testBit i}

def N := 0x12e8becc331545aaa5b87220eda7dc8952c3cdf2ee99240a86af6e766bc8e6c25b1ac4f654d401f00edc7894bc39a2ae45b8664d81052f8da37da36cf676c02506da285395ae53c9316167

def g : ℕ → ℕ
  | 0 => 0
  | n+1 => g n ^^^ 2 ^ (N / 9 ^ n % 9)

lemma M a b : F (a ^^^ b) = F a ∆ F b := by
  ext
  simp [F, Finset.mem_symmDiff]
  grind

lemma A n : (Hypercube 9).Adj (F (g (n + 1))) (F (g n)) := by
  have := (by decide +kernel : ∀ t : Fin 9, (F (2 ^ t.1)).card = 1) (.ofNat 9 (N / 9 ^ n))
  have := M (g (n + 1)) (g n)
  refine ⟨fun e ↦ ?_, ?_⟩ <;> simp_all [g, Nat.xor_comm (g n)]

def w : ∀ n, (Hypercube 9).Walk (F (g n)) (F (g 0))
  | 0 => .nil
  | n+1 => .cons (A n) (w n)

lemma v n k : (w n).getVert k = F (g (n - k)) := by
  induction n generalizing k <;> cases k <;> simp_all [w]

lemma K i j (h : i < 191) (k : j < i) : F (g i) = F (g j) ∨ (Hypercube 9).Adj (F (g i)) (F (g j)) →
    i = j + 1 ∧ F (g i) ≠ F (g j) := by
  have := (by decide +kernel : ∀ i < 191, ∀ j < i, min (i - j) 2 ≤ (F (g i ^^^ g j)).card) i h j k
  rintro (e | ⟨_, e | e⟩) <;> simp_all [M, symmDiff_comm] <;> omega

theorem OMA.solution : type_of% @SnakeInBox.snake_dim_nine_lower_bound := by
  have l : (w 190).length = 190 := by rfl
  refine le_csSup ⟨_, fun _ ⟨_, _, _, _, _, h, _, e⟩ ↦ e ▸ h.length_lt.le⟩
    ⟨_, fun x a y b h ↦ ?_, _, _, w 190,
      (IsPath.getVert_injOn_iff _).1 fun i _ j _ _ ↦ ?_, rfl, l⟩ <;>
    simp [v, l, mem_support_iff_exists_getVert, toSubgraph_adj_iff] at * <;>
    grind [K, Adj.symm, Adj.ne]
