import OMAReductions.R_arxiv_2512_10676_R1

/-!
Structural reduction for neutral internal edges in anti-Ramsey numbers of `kP4 ∪ tP2` (`1 ≤ t ≤ k`).
We prove unconditionally:
1. All large host orders `n ≥ 22*k + 2*t` for `2 ≤ k`, `1 ≤ t ≤ k` from the single base-order
   upper bound `H2` at `n = 22*k + 2*t`, via a low-degree path-packing lemma
   (`packing_core_low_deg`) and vertex-deletion induction (`deletion_step_le`, `delete_vertex`,
   `upper_bound_large`).
2. The entire single-`P4` slice `k = 1, t = 1` for all `n ≥ 6` (`p4_free_edges_le_card`,
   `one_path_neutrality`).
3. The entire spanning boundary `n = 4*k + 2*t` for all `k ≥ 1, t ≥ 1` (`spanning_step`,
   `spanning_neutrality`).
Only the bounded intermediate host window `4*k + 2*t < n < 22*k + 2*t` (`H1`) and the pinned
base order `n = 22*k + 2*t` (`H2`), both restricted to `2 ≤ k`, remain.
-/

open OMA.S_arxiv_2512_10676

namespace OMA.R_arxiv_2512_10676_R1_H1_R1

def H1 : Prop :=
  ∀ n k t : ℕ, 2 ≤ k → 1 ≤ t → t ≤ k → 4*k+2*t < n → n < 22*k+2*t →
    (n ≠ 11 ∨ k ≠ 2 ∨ t ≠ 1) →
    2*t < n-(4*k+2*t)+5 →
    (8*k+2*t < n ∨ 2*(2*k+t)^2 ≤ (2*k+t)+4*(n-(4*k+2*t))+16*k^2) →
    ∀ S : Finset (Fin k), antiRamsey n k t S = antiRamsey n k t ∅

def H2 : Prop :=
  ∀ k t : ℕ, 2 ≤ k → 1 ≤ t → t ≤ k →
    ∀ c : Coloring (22*k+2*t),
      HasRainbow (t:=t) c (Finset.univ : Finset (Fin k)) →
      ¬ HasRainbow (t:=t) c (∅ : Finset (Fin k)) →
      2*usedColors c ≤ (2*k+t-2)*(2*(22*k+2*t)-(2*k+t)+1)+2

theorem fin4_cases (p : Fin 4 → Prop) (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3) :
    ∀ l, p l := by
  intro l
  fin_cases l
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem inj4 {V : Type} {a b c z : V} (hab : a ≠ b) (hac : a ≠ c) (haz : a ≠ z) (hbc : b ≠ c)
    (hbz : b ≠ z) (hcz : c ≠ z) : Function.Injective ![a, b, c, z] := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact absurd h hab
    | exact absurd h hac
    | exact absurd h haz
    | exact absurd h hbc
    | exact absurd h hbz
    | exact absurd h hcz
    | exact absurd h.symm hab
    | exact absurd h.symm hac
    | exact absurd h.symm haz
    | exact absurd h.symm hbc
    | exact absurd h.symm hbz
    | exact absurd h.symm hcz

theorem emb_of_card {α : Type} (N : Finset α) (m : ℕ) (h : m ≤ N.card) :
    ∃ y : Fin m → α, Function.Injective y ∧ ∀ j, y j ∈ N := by
  refine ⟨fun j => (N.equivFin.symm (Fin.castLE h j)).1, ?_,
    fun j => (N.equivFin.symm (Fin.castLE h j)).2⟩
  intro i j hij
  exact Fin.castLE_injective h (N.equivFin.symm.injective (Subtype.val_injective hij))

theorem fin4_sum_le_three (p : Fin 4 → Prop) [DecidablePred p] (m : Fin 4) (hm : ¬ p m) :
    ∑ l : Fin 4, (if p l then 1 else 0 : ℕ) ≤ 3 := by
  have hsub := Finset.sum_erase_add (Finset.univ : Finset (Fin 4))
    (fun l => (if p l then 1 else 0 : ℕ)) (Finset.mem_univ m)
  have hle := Finset.sum_le_card_nsmul ((Finset.univ : Finset (Fin 4)).erase m)
    (fun l => (if p l then 1 else 0 : ℕ)) 1 (fun _ _ => by split_ifs <;> omega)
  have hcard : ((Finset.univ : Finset (Fin 4)).erase m).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ m)]
    simp
  rw [if_neg hm] at hsub
  simp only [smul_eq_mul] at hle
  omega

theorem fin4_three_of_sum (p : Fin 4 → Prop) [DecidablePred p]
    (h3 : 3 ≤ ∑ l : Fin 4, (if p l then 1 else 0 : ℕ))
    (m l : Fin 4) (hm : ¬ p m) (hne : l ≠ m) : p l := by
  by_contra hnl
  have h1 := Finset.sum_erase_add (Finset.univ : Finset (Fin 4))
    (fun x => (if p x then 1 else 0 : ℕ)) (Finset.mem_univ m)
  have hlm : l ∈ (Finset.univ : Finset (Fin 4)).erase m :=
    Finset.mem_erase.mpr ⟨hne, Finset.mem_univ l⟩
  have h2 := Finset.sum_erase_add ((Finset.univ : Finset (Fin 4)).erase m)
    (fun x => (if p x then 1 else 0 : ℕ)) hlm
  have hle := Finset.sum_le_card_nsmul (((Finset.univ : Finset (Fin 4)).erase m).erase l)
    (fun x => (if p x then 1 else 0 : ℕ)) 1 (fun _ _ => by split_ifs <;> omega)
  have hc1 : (((Finset.univ : Finset (Fin 4)).erase m).erase l).card = 2 := by
    rw [Finset.card_erase_of_mem hlm, Finset.card_erase_of_mem (Finset.mem_univ m)]
    simp
  rw [if_neg hm] at h1
  rw [if_neg hnl] at h2
  simp only [smul_eq_mul] at hle
  omega

theorem greedy_emb {α : Type} [DecidableEq α] :
    ∀ (m : ℕ) (A : Fin m → Finset α), (∀ j, m ≤ (A j).card) →
      ∃ u : Fin m → α, Function.Injective u ∧ ∀ j, u j ∈ A j := by
  intro m
  induction m with
  | zero =>
    intro _ _
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro A hA
    obtain ⟨u0, hu0inj, hu0mem⟩ := ih (fun j => A j.castSucc) (fun j => by
      have h := hA j.castSucc
      omega)
    have hex : ∃ x ∈ A (Fin.last m), ∀ j : Fin m, u0 j ≠ x := by
      by_contra hno
      push Not at hno
      have hsub : A (Fin.last m) ⊆ Finset.univ.image u0 := by
        intro x hx
        obtain ⟨j, hj⟩ := hno x hx
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
      have h1 := Finset.card_le_card hsub
      have h2 : (Finset.univ.image u0).card ≤ m := by
        calc (Finset.univ.image u0).card ≤ (Finset.univ : Finset (Fin m)).card :=
              Finset.card_image_le
          _ = m := by simp
      have h3 := hA (Fin.last m)
      omega
    obtain ⟨x, hxA, hxne⟩ := hex
    refine ⟨fun i => if h : i.val < m then u0 ⟨i.val, h⟩ else x, ?_, ?_⟩
    · intro i j hij
      dsimp only at hij
      by_cases hi : i.val < m <;> by_cases hj : j.val < m
      · rw [dif_pos hi, dif_pos hj] at hij
        exact Fin.ext (congrArg (fun z : Fin m => z.val) (hu0inj hij))
      · rw [dif_pos hi, dif_neg hj] at hij
        exact absurd hij (hxne ⟨i.val, hi⟩)
      · rw [dif_neg hi, dif_pos hj] at hij
        exact absurd hij.symm (hxne ⟨j.val, hj⟩)
      · exact Fin.ext (by omega)
    · intro j
      dsimp only
      by_cases hj : j.val < m
      · rw [dif_pos hj]
        have heq : A j = A (⟨j.val, hj⟩ : Fin m).castSucc := congrArg A (Fin.ext rfl)
        rw [heq]
        exact hu0mem ⟨j.val, hj⟩
      · rw [dif_neg hj]
        have heq : A j = A (Fin.last m) := congrArg A (Fin.ext (by simp [Fin.last]; omega))
        rw [heq]
        exact hxA

theorem exists_max_card {α : Type} [Fintype α] [DecidableEq α] (good : Finset α → Prop)
    (h0 : good ∅) : ∃ P, good P ∧ ∀ P', good P' → P'.card ≤ P.card := by
  classical
  have hne : (Finset.univ.filter good).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
  obtain ⟨P, hP, hmax⟩ := Finset.exists_max_image _ Finset.card hne
  exact ⟨P, (Finset.mem_filter.mp hP).2,
    fun P' h' => hmax P' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)⟩

theorem insert_good {V : Type} [DecidableEq (Fin 4 → V)] (adj : V → V → Prop)
    (P : Finset (Fin 4 → V)) (r : Fin 4 → V)
    (hpath : ∀ Q ∈ P, Function.Injective Q ∧ adj (Q 0) (Q 1) ∧ adj (Q 1) (Q 2) ∧ adj (Q 2) (Q 3))
    (hdisj : ∀ Q ∈ P, ∀ Q' ∈ P, ∀ l l' : Fin 4, Q l = Q' l' → Q = Q')
    (hr : Function.Injective r ∧ adj (r 0) (r 1) ∧ adj (r 1) (r 2) ∧ adj (r 2) (r 3))
    (hnew : ∀ l, ∀ Q' ∈ P, ∀ l', r l ≠ Q' l') :
    ((∀ Q ∈ insert r P,
        Function.Injective Q ∧ adj (Q 0) (Q 1) ∧ adj (Q 1) (Q 2) ∧ adj (Q 2) (Q 3)) ∧
      (∀ Q ∈ insert r P, ∀ Q' ∈ insert r P, ∀ l l' : Fin 4, Q l = Q' l' → Q = Q')) ∧
      r ∉ P := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro Q hQ
    rcases Finset.mem_insert.mp hQ with h | h
    · rw [h]
      exact hr
    · exact hpath Q h
  · intro Q hQ Q' hQ' l l' h
    rcases Finset.mem_insert.mp hQ with h1 | h1 <;> rcases Finset.mem_insert.mp hQ' with h2 | h2
    · rw [h1, h2]
    · rw [h1] at h
      exact absurd h (hnew l Q' h2 l')
    · rw [h2] at h
      exact absurd h.symm (hnew l' Q h1 l)
    · exact hdisj Q h1 Q' h2 l l' h
  · intro hmem
    exact hnew 0 r hmem 0 rfl

theorem k44_pairs (B : Fin 4 → Fin 4 → Prop) (p : Fin 4 → Fin 4) (hp : Function.Injective p)
    (hm : ∀ j, B j (p j)) (a b a' b' : Fin 4)
    (hab : a ≠ b) (haa' : a ≠ a') (hab' : a ≠ b') (hba' : b ≠ a') (hbb' : b ≠ b')
    (ha'b' : a' ≠ b')
    (h1 : B b (p a) ∨ B a (p b)) (h2 : B b' (p a') ∨ B a' (p b')) :
    ∃ a b a' b' c d c' d' : Fin 4, a ≠ b ∧ a ≠ a' ∧ a ≠ b' ∧ b ≠ a' ∧ b ≠ b' ∧ a' ≠ b' ∧
      c ≠ d ∧ c ≠ c' ∧ c ≠ d' ∧ d ≠ c' ∧ d ≠ d' ∧ c' ≠ d' ∧
      B a c ∧ B b c ∧ B b d ∧ B a' c' ∧ B b' c' ∧ B b' d' := by
  have i : ∀ x y : Fin 4, x ≠ y → p x ≠ p y := fun x y h e => h (hp e)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact ⟨a, b, a', b', p a, p b, p a', p b', hab, haa', hab', hba', hbb', ha'b',
      i _ _ hab, i _ _ haa', i _ _ hab', i _ _ hba', i _ _ hbb', i _ _ ha'b',
      hm a, h1, hm b, hm a', h2, hm b'⟩
  · exact ⟨a, b, b', a', p a, p b, p b', p a', hab, hab', haa', hbb', hba', ha'b'.symm,
      i _ _ hab, i _ _ hab', i _ _ haa', i _ _ hbb', i _ _ hba', i _ _ ha'b'.symm,
      hm a, h1, hm b, hm b', h2, hm a'⟩
  · exact ⟨b, a, a', b', p b, p a, p a', p b', hab.symm, hba', hbb', haa', hab', ha'b',
      i _ _ hab.symm, i _ _ hba', i _ _ hbb', i _ _ haa', i _ _ hab', i _ _ ha'b',
      hm b, h1, hm a, hm a', h2, hm b'⟩
  · exact ⟨b, a, b', a', p b, p a, p b', p a', hab.symm, hbb', hba', hab', haa', ha'b'.symm,
      i _ _ hab.symm, i _ _ hbb', i _ _ hba', i _ _ hab', i _ _ haa', i _ _ ha'b'.symm,
      hm b, h1, hm a, hm b', h2, hm a'⟩

theorem k44_perm (B : Fin 4 → Fin 4 → Prop) (cnt : Fin 4 → Fin 4 → ℕ)
    (hcnt : ∀ j l, cnt j l ≤ 1) (hB : ∀ j l, cnt j l = 1 → B j l)
    (p : Fin 4 → Fin 4) (hp : Function.Injective p) (hm : ∀ j, cnt j (p j) = 1)
    (hs : 9 ≤ cnt 1 (p 0) + cnt 0 (p 1) + cnt 2 (p 0) + cnt 0 (p 2) + cnt 3 (p 0) + cnt 0 (p 3)
      + cnt 2 (p 1) + cnt 1 (p 2) + cnt 3 (p 1) + cnt 1 (p 3) + cnt 3 (p 2) + cnt 2 (p 3)) :
    ∃ a b a' b' c d c' d' : Fin 4, a ≠ b ∧ a ≠ a' ∧ a ≠ b' ∧ b ≠ a' ∧ b ≠ b' ∧ a' ≠ b' ∧
      c ≠ d ∧ c ≠ c' ∧ c ≠ d' ∧ d ≠ c' ∧ d ≠ d' ∧ c' ≠ d' ∧
      B a c ∧ B b c ∧ B b d ∧ B a' c' ∧ B b' c' ∧ B b' d' := by
  have c10 := hcnt 1 (p 0)
  have c01 := hcnt 0 (p 1)
  have c20 := hcnt 2 (p 0)
  have c02 := hcnt 0 (p 2)
  have c30 := hcnt 3 (p 0)
  have c03 := hcnt 0 (p 3)
  have c21 := hcnt 2 (p 1)
  have c12 := hcnt 1 (p 2)
  have c31 := hcnt 3 (p 1)
  have c13 := hcnt 1 (p 3)
  have c32 := hcnt 3 (p 2)
  have c23 := hcnt 2 (p 3)
  have hmB : ∀ j, B j (p j) := fun j => hB _ _ (hm j)
  by_cases k1 : (cnt 1 (p 0) = 1 ∨ cnt 0 (p 1) = 1) ∧ (cnt 3 (p 2) = 1 ∨ cnt 2 (p 3) = 1)
  · exact k44_pairs B p hp hmB 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (k1.1.imp (hB _ _) (hB _ _)) (k1.2.imp (hB _ _) (hB _ _))
  by_cases k2 : (cnt 2 (p 0) = 1 ∨ cnt 0 (p 2) = 1) ∧ (cnt 3 (p 1) = 1 ∨ cnt 1 (p 3) = 1)
  · exact k44_pairs B p hp hmB 0 2 1 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (k2.1.imp (hB _ _) (hB _ _)) (k2.2.imp (hB _ _) (hB _ _))
  by_cases k3 : (cnt 3 (p 0) = 1 ∨ cnt 0 (p 3) = 1) ∧ (cnt 2 (p 1) = 1 ∨ cnt 1 (p 2) = 1)
  · exact k44_pairs B p hp hmB 0 3 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (k3.1.imp (hB _ _) (hB _ _)) (k3.2.imp (hB _ _) (hB _ _))
  exfalso
  have b1 : cnt 1 (p 0) + cnt 0 (p 1) = 0 ∨ cnt 3 (p 2) + cnt 2 (p 3) = 0 := by
    by_contra hh
    exact k1 ⟨by omega, by omega⟩
  have b2 : cnt 2 (p 0) + cnt 0 (p 2) = 0 ∨ cnt 3 (p 1) + cnt 1 (p 3) = 0 := by
    by_contra hh
    exact k2 ⟨by omega, by omega⟩
  have b3 : cnt 3 (p 0) + cnt 0 (p 3) = 0 ∨ cnt 2 (p 1) + cnt 1 (p 2) = 0 := by
    by_contra hh
    exact k3 ⟨by omega, by omega⟩
  omega

theorem k44 (B : Fin 4 → Fin 4 → Prop) (cnt : Fin 4 → Fin 4 → ℕ)
    (hcnt : ∀ j l, cnt j l ≤ 1) (hB : ∀ j l, cnt j l = 1 → B j l)
    (h : 13 ≤ ∑ j : Fin 4, ∑ l : Fin 4, cnt j l) :
    ∃ a b a' b' c d c' d' : Fin 4, a ≠ b ∧ a ≠ a' ∧ a ≠ b' ∧ b ≠ a' ∧ b ≠ b' ∧ a' ≠ b' ∧
      c ≠ d ∧ c ≠ c' ∧ c ≠ d' ∧ d ≠ c' ∧ d ≠ d' ∧ c' ≠ d' ∧
      B a c ∧ B b c ∧ B b d ∧ B a' c' ∧ B b' c' ∧ B b' d' := by
  simp only [Fin.sum_univ_four] at h
  have c00 := hcnt 0 0
  have c01 := hcnt 0 1
  have c02 := hcnt 0 2
  have c03 := hcnt 0 3
  have c10 := hcnt 1 0
  have c11 := hcnt 1 1
  have c12 := hcnt 1 2
  have c13 := hcnt 1 3
  have c20 := hcnt 2 0
  have c21 := hcnt 2 1
  have c22 := hcnt 2 2
  have c23 := hcnt 2 3
  have c30 := hcnt 3 0
  have c31 := hcnt 3 1
  have c32 := hcnt 3 2
  have c33 := hcnt 3 3
  by_cases g0 : cnt 0 0 = 1 ∧ cnt 1 1 = 1 ∧ cnt 2 2 = 1 ∧ cnt 3 3 = 1
  · refine k44_perm B cnt hcnt hB ![0, 1, 2, 3]
      (inj4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (fin4_cases _ g0.1 g0.2.1 g0.2.2.1 g0.2.2.2) ?_
    show 9 ≤ cnt 1 0 + cnt 0 1 + cnt 2 0 + cnt 0 2 + cnt 3 0 + cnt 0 3 + cnt 2 1 + cnt 1 2
      + cnt 3 1 + cnt 1 3 + cnt 3 2 + cnt 2 3
    omega
  by_cases g1 : cnt 0 1 = 1 ∧ cnt 1 2 = 1 ∧ cnt 2 3 = 1 ∧ cnt 3 0 = 1
  · refine k44_perm B cnt hcnt hB ![1, 2, 3, 0]
      (inj4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (fin4_cases _ g1.1 g1.2.1 g1.2.2.1 g1.2.2.2) ?_
    show 9 ≤ cnt 1 1 + cnt 0 2 + cnt 2 1 + cnt 0 3 + cnt 3 1 + cnt 0 0 + cnt 2 2 + cnt 1 3
      + cnt 3 2 + cnt 1 0 + cnt 3 3 + cnt 2 0
    omega
  by_cases g2 : cnt 0 2 = 1 ∧ cnt 1 3 = 1 ∧ cnt 2 0 = 1 ∧ cnt 3 1 = 1
  · refine k44_perm B cnt hcnt hB ![2, 3, 0, 1]
      (inj4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (fin4_cases _ g2.1 g2.2.1 g2.2.2.1 g2.2.2.2) ?_
    show 9 ≤ cnt 1 2 + cnt 0 3 + cnt 2 2 + cnt 0 0 + cnt 3 2 + cnt 0 1 + cnt 2 3 + cnt 1 0
      + cnt 3 3 + cnt 1 1 + cnt 3 0 + cnt 2 1
    omega
  by_cases g3 : cnt 0 3 = 1 ∧ cnt 1 0 = 1 ∧ cnt 2 1 = 1 ∧ cnt 3 2 = 1
  · refine k44_perm B cnt hcnt hB ![3, 0, 1, 2]
      (inj4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (fin4_cases _ g3.1 g3.2.1 g3.2.2.1 g3.2.2.2) ?_
    show 9 ≤ cnt 1 3 + cnt 0 0 + cnt 2 3 + cnt 0 1 + cnt 3 3 + cnt 0 2 + cnt 2 0 + cnt 1 1
      + cnt 3 0 + cnt 1 2 + cnt 3 1 + cnt 2 2
    omega
  exfalso
  have s0 : cnt 0 0 + cnt 1 1 + cnt 2 2 + cnt 3 3 ≤ 3 := by
    by_contra hh
    exact g0 ⟨by omega, by omega, by omega, by omega⟩
  have s1 : cnt 0 1 + cnt 1 2 + cnt 2 3 + cnt 3 0 ≤ 3 := by
    by_contra hh
    exact g1 ⟨by omega, by omega, by omega, by omega⟩
  have s2 : cnt 0 2 + cnt 1 3 + cnt 2 0 + cnt 3 1 ≤ 3 := by
    by_contra hh
    exact g2 ⟨by omega, by omega, by omega, by omega⟩
  have s3 : cnt 0 3 + cnt 1 0 + cnt 2 1 + cnt 3 2 ≤ 3 := by
    by_contra hh
    exact g3 ⟨by omega, by omega, by omega, by omega⟩
  omega

theorem fin4_avoid_two (x y : Fin 4) : ∃ z : Fin 4, z ≠ x ∧ z ≠ y := by
  by_contra h
  push Not at h
  have hsub : (Finset.univ : Finset (Fin 4)) ⊆ {x, y} := by
    intro z _
    by_cases hzx : z = x
    · simp [hzx]
    · simp [h z hzx]
  have h1 := Finset.card_le_card hsub
  have h2 : ({x, y} : Finset (Fin 4)).card ≤ 2 := Finset.card_le_two
  have h3 : (Finset.univ : Finset (Fin 4)).card = 4 := by simp
  omega

theorem fin4_avoid_three (x y w : Fin 4) : ∃ z : Fin 4, z ≠ x ∧ z ≠ y ∧ z ≠ w := by
  by_contra h
  push Not at h
  have hsub : (Finset.univ : Finset (Fin 4)) ⊆ {x, y, w} := by
    intro z _
    by_cases hzx : z = x
    · simp [hzx]
    · by_cases hzy : z = y
      · simp [hzy]
      · simp [h z hzx hzy]
  have h1 := Finset.card_le_card hsub
  have h2 : ({x, y, w} : Finset (Fin 4)).card ≤ 3 := Finset.card_le_three
  have h3 : (Finset.univ : Finset (Fin 4)).card = 4 := by simp
  omega

theorem k44_diff_miss (B : Fin 4 → Fin 4 → Prop) (m : Fin 4 → Fin 4)
    (hm : ∀ j l, l ≠ m j → B j l) (hne : m 0 ≠ m 1) :
    ∃ a b a' b' c d c' d' : Fin 4, a ≠ b ∧ a ≠ a' ∧ a ≠ b' ∧ b ≠ a' ∧ b ≠ b' ∧ a' ≠ b' ∧
      c ≠ d ∧ c ≠ c' ∧ c ≠ d' ∧ d ≠ c' ∧ d ≠ d' ∧ c' ≠ d' ∧
      B a c ∧ B b c ∧ B b d ∧ B a' c' ∧ B b' c' ∧ B b' d' := by
  have hcd : ∃ c d : Fin 4, c ≠ d ∧ c ≠ m 2 ∧ c ≠ m 3 ∧ d ≠ m 3 ∧
      (c = m 0 ∨ c = m 1 ∨ d = m 0 ∨ d = m 1) := by
    by_cases h0 : m 0 ≠ m 2 ∧ m 0 ≠ m 3
    · obtain ⟨d, hdc, hd3⟩ := fin4_avoid_two (m 0) (m 3)
      exact ⟨m 0, d, hdc.symm, h0.1, h0.2, hd3, Or.inl rfl⟩
    · by_cases h1 : m 1 ≠ m 2 ∧ m 1 ≠ m 3
      · obtain ⟨d, hdc, hd3⟩ := fin4_avoid_two (m 1) (m 3)
        exact ⟨m 1, d, hdc.symm, h1.1, h1.2, hd3, Or.inr (Or.inl rfl)⟩
      · obtain ⟨c, hc2, hc3⟩ := fin4_avoid_two (m 2) (m 3)
        have hsub : ({m 0, m 1} : Finset (Fin 4)) ⊆ {m 2, m 3} := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · by_contra hz23
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz23
            exact h0 hz23
          · rw [Finset.mem_singleton.mp hz']
            by_contra hz23
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz23
            exact h1 hz23
        have hcard01 : ({m 0, m 1} : Finset (Fin 4)).card = 2 := Finset.card_pair hne
        have hcard23 : ({m 2, m 3} : Finset (Fin 4)).card ≤ 2 := Finset.card_le_two
        have heq : ({m 0, m 1} : Finset (Fin 4)) = {m 2, m 3} :=
          Finset.eq_of_subset_of_card_le hsub (by omega)
        have hm23 : m 2 ≠ m 3 := by
          intro e
          rw [e, Finset.pair_eq_singleton] at heq
          have := congrArg Finset.card heq
          simp [hcard01] at this
        have hm2in : m 2 ∈ ({m 0, m 1} : Finset (Fin 4)) := by
          rw [heq]
          simp
        rcases Finset.mem_insert.mp hm2in with hm20 | hm21
        · exact ⟨c, m 2, hc2, hc2, hc3, hm23, Or.inr (Or.inr (Or.inl hm20))⟩
        · exact ⟨c, m 2, hc2, hc2, hc3, hm23,
            Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp hm21)))⟩
  obtain ⟨c, d, hcd_ne, hc2, hc3, hd3, hhit⟩ := hcd
  have hc' : ∃ c' : Fin 4, c' ≠ c ∧ c' ≠ d ∧ c' ≠ m 0 ∧ c' ≠ m 1 := by
    rcases hhit with rfl | rfl | rfl | rfl
    · obtain ⟨c', h1, h2, h3⟩ := fin4_avoid_three (m 0) d (m 1)
      exact ⟨c', h1, h2, h1, h3⟩
    · obtain ⟨c', h1, h2, h3⟩ := fin4_avoid_three (m 1) d (m 0)
      exact ⟨c', h1, h2, h3, h1⟩
    · obtain ⟨c', h1, h2, h3⟩ := fin4_avoid_three c (m 0) (m 1)
      exact ⟨c', h1, h2, h2, h3⟩
    · obtain ⟨c', h1, h2, h3⟩ := fin4_avoid_three c (m 1) (m 0)
      exact ⟨c', h1, h2, h3, h2⟩
  obtain ⟨c', hc'c, hc'd, hc'0, hc'1⟩ := hc'
  obtain ⟨d', hd'c, hd'd, hd'c'⟩ := fin4_avoid_three c d c'
  by_cases hd'1 : d' ≠ m 1
  · exact ⟨2, 3, 0, 1, c, d, c', d', by decide, by decide, by decide, by decide, by decide,
      by decide, hcd_ne, hc'c.symm, hd'c.symm, hc'd.symm, hd'd.symm, hd'c'.symm,
      hm 2 c hc2, hm 3 c hc3, hm 3 d hd3, hm 0 c' hc'0, hm 1 c' hc'1, hm 1 d' hd'1⟩
  · push Not at hd'1
    have hd'0 : d' ≠ m 0 := by
      rw [hd'1]
      exact hne.symm
    exact ⟨2, 3, 1, 0, c, d, c', d', by decide, by decide, by decide, by decide, by decide,
      by decide, hcd_ne, hc'c.symm, hd'c.symm, hc'd.symm, hd'd.symm, hd'c'.symm,
      hm 2 c hc2, hm 3 c hc3, hm 3 d hd3, hm 1 c' hc'1, hm 0 c' hc'0, hm 0 d' hd'0⟩

theorem p4_three_nb (m : Fin 4) :
    ∃ a c r : Fin 4,
      r = (if m.val < 2 then 3 else 0) ∧
      m ≠ a ∧ m ≠ c ∧ m ≠ r ∧ a ≠ c ∧ a ≠ r ∧ c ≠ r ∧
      ((m = 0 ∧ a = 1) ∨ (m = 1 ∧ a = 0) ∨ (m = 2 ∧ a = 3) ∨ (m = 3 ∧ a = 2)) := by
  fin_cases m
  · exact ⟨1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨0, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · exact ⟨3, 1, 0, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  · exact ⟨2, 1, 0, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩

theorem p4_step_adj {V : Type} (adj : V → V → Prop) (hsym : ∀ u v, adj u v → adj v u)
    (Q : Fin 4 → V) (h01 : adj (Q 0) (Q 1)) (_h12 : adj (Q 1) (Q 2)) (h23 : adj (Q 2) (Q 3))
    (m a : Fin 4)
    (hma : (m = 0 ∧ a = 1) ∨ (m = 1 ∧ a = 0) ∨ (m = 2 ∧ a = 3) ∨ (m = 3 ∧ a = 2)) :
    adj (Q m) (Q a) := by
  rcases hma with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h01
  · exact hsym _ _ h01
  · exact h23
  · exact hsym _ _ h23

theorem touch_two {V : Type} (adj : V → V → Prop) (X : Finset V) (σ : V → V)
    (h1 : ∀ u v, adj u v → u ∉ X → v ∉ X → v = σ u)
    (hsym : ∀ u v, adj u v → adj v u)
    (Q : Fin 4 → V) (hQ : Function.Injective Q) (a01 : adj (Q 0) (Q 1))
    (a12 : adj (Q 1) (Q 2)) (a23 : adj (Q 2) (Q 3)) :
    ∃ u1 u2 : V, ∀ l, Q l ∉ X → (Q l = u1 ∨ Q l = σ u1 ∨ Q l = u2 ∨ Q l = σ u2) := by
  by_cases h1X : Q 1 ∈ X
  · by_cases h2X : Q 2 ∈ X
    · exact ⟨Q 0, Q 3, fin4_cases _ (fun _ => Or.inl rfl) (fun h => absurd h1X h)
        (fun h => absurd h2X h) (fun _ => Or.inr (Or.inr (Or.inl rfl)))⟩
    · exact ⟨Q 2, Q 0, fin4_cases _ (fun _ => Or.inr (Or.inr (Or.inl rfl)))
        (fun h => absurd h1X h) (fun _ => Or.inl rfl)
        (fun h => Or.inr (Or.inl (h1 _ _ a23 h2X h)))⟩
  · by_cases h2X : Q 2 ∈ X
    · exact ⟨Q 1, Q 3, fin4_cases _ (fun h => Or.inr (Or.inl (h1 _ _ (hsym _ _ a01) h1X h)))
        (fun _ => Or.inl rfl) (fun h => absurd h2X h)
        (fun _ => Or.inr (Or.inr (Or.inl rfl)))⟩
    · have e12 : Q 2 = σ (Q 1) := h1 _ _ a12 h1X h2X
      have e21 : Q 1 = σ (Q 2) := h1 _ _ (hsym _ _ a12) h2X h1X
      have n02 : Q 0 ≠ Q 2 := fun e => absurd (hQ e) (by decide)
      have n31 : Q 3 ≠ Q 1 := fun e => absurd (hQ e) (by decide)
      exact ⟨Q 1, Q 1, fin4_cases _
        (fun h => absurd ((h1 _ _ (hsym _ _ a01) h1X h).trans e12.symm) n02)
        (fun _ => Or.inl rfl) (fun _ => Or.inr (Or.inl e12))
        (fun h => absurd ((h1 _ _ a23 h2X h).trans e21.symm) n31)⟩

theorem packing_core_low_deg {V : Type} [Fintype V] [DecidableEq V] (adj : V → V → Prop)
    (hsym : ∀ u v, adj u v → adj v u) (hirr : ∀ u, ¬ adj u u)
    (X : Finset V) (σ : V → V)
    (hσW : ∀ u, u ∉ X → σ u ∉ X) (hσσ : ∀ u, u ∉ X → σ (σ u) = u)
    (hσadj : ∀ u, u ∉ X → adj u (σ u))
    (k d : ℕ) (hk : 2 ≤ k) (hd : 2 * k ≤ d)
    (nb : V → Finset V) (hnb : ∀ x, x ∈ X → ∀ u, u ∈ nb x → adj x u)
    (hdeg : ∀ x, x ∈ X → d ≤ (nb x).card) (hX : 18 * k ≤ X.card) :
    ∃ P : Finset (Fin 4 → V), k ≤ P.card ∧
      (∀ Q ∈ P, Function.Injective Q ∧ adj (Q 0) (Q 1) ∧ adj (Q 1) (Q 2) ∧ adj (Q 2) (Q 3)) ∧
      (∀ Q ∈ P, ∀ Q' ∈ P, ∀ l l' : Fin 4, Q l = Q' l' → Q = Q') := by
  classical
  obtain ⟨P, ⟨hpath, hdisj⟩, hPmax⟩ := exists_max_card
    (fun P : Finset (Fin 4 → V) =>
      (∀ Q ∈ P, Function.Injective Q ∧ adj (Q 0) (Q 1) ∧ adj (Q 1) (Q 2) ∧ adj (Q 2) (Q 3)) ∧
      (∀ Q ∈ P, ∀ Q' ∈ P, ∀ l l' : Fin 4, Q l = Q' l' → Q = Q'))
    ⟨fun _ h => absurd h (by simp), fun _ h => absurd h (by simp)⟩
  by_contra hcon
  have hi : P.card + 1 ≤ k := by
    by_contra h
    exact hcon ⟨P, by omega, hpath, hdisj⟩
  have ne_of_adj : ∀ p q, adj p q → p ≠ q := by
    intro p q h e
    subst e
    exact hirr _ h
  obtain ⟨U, hUdef, hUcard⟩ : ∃ U : Finset V,
      (∀ u, u ∈ U ↔ ∃ Q ∈ P, ∃ l, Q l = u) ∧ U.card ≤ 4 * P.card := by
    refine ⟨P.biUnion (fun Q => Finset.univ.image Q), fun u => by simp, ?_⟩
    calc (P.biUnion (fun Q => Finset.univ.image Q)).card
        ≤ ∑ Q ∈ P, (Finset.univ.image Q).card := Finset.card_biUnion_le
      _ ≤ ∑ _Q ∈ P, 4 := Finset.sum_le_sum (fun Q _ => by
          calc (Finset.univ.image Q).card ≤ (Finset.univ : Finset (Fin 4)).card :=
                Finset.card_image_le
            _ = 4 := by simp)
      _ = 4 * P.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  obtain ⟨out, hout⟩ : ∃ out : V → Finset V, ∀ x u, u ∈ out x ↔ (u ∈ nb x ∧ u ∉ U) :=
    ⟨fun x => (nb x).filter (fun u => u ∉ U), fun x u => by simp⟩
  obtain ⟨inU, hinU⟩ : ∃ inU : V → Finset V, ∀ x u, u ∈ inU x ↔ (u ∈ nb x ∧ u ∈ U) :=
    ⟨fun x => (nb x).filter (fun u => u ∈ U), fun x u => by simp⟩
  have hinU_deg : ∀ x, x ∈ X → d ≤ (out x).card + (inU x).card := by
    intro x hx
    have hsub : nb x ⊆ out x ∪ inU x := by
      intro u hu
      by_cases huU : u ∈ U
      · exact Finset.mem_union_right _ ((hinU x u).mpr ⟨hu, huU⟩)
      · exact Finset.mem_union_left _ ((hout x u).mpr ⟨hu, huU⟩)
    have h1 := hdeg x hx
    have h2 := Finset.card_le_card hsub
    have h3 := Finset.card_union_le (out x) (inU x)
    omega
  have hinU_sum : ∀ x, (inU x).card ≤ ∑ Q ∈ P, ∑ l : Fin 4, (if Q l ∈ nb x then 1 else 0 : ℕ) := by
    intro x
    have hsub : inU x ⊆ P.biUnion
        (fun Q => (Finset.univ.filter (fun l => Q l ∈ nb x)).image Q) := by
      intro u hu
      obtain ⟨hunb, huU⟩ := (hinU x u).mp hu
      obtain ⟨Q, hQ, l, rfl⟩ := (hUdef u).mp huU
      exact Finset.mem_biUnion.mpr ⟨Q, hQ,
        Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hunb⟩, rfl⟩⟩
    calc (inU x).card
        ≤ (P.biUnion (fun Q => (Finset.univ.filter (fun l => Q l ∈ nb x)).image Q)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ Q ∈ P, ((Finset.univ.filter (fun l => Q l ∈ nb x)).image Q).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ Q ∈ P, ∑ l : Fin 4, (if Q l ∈ nb x then 1 else 0 : ℕ) :=
          Finset.sum_le_sum (fun Q _ => by
            calc ((Finset.univ.filter (fun l => Q l ∈ nb x)).image Q).card
                ≤ (Finset.univ.filter (fun l => Q l ∈ nb x)).card := Finset.card_image_le
              _ = ∑ l : Fin 4, (if Q l ∈ nb x then 1 else 0 : ℕ) := Finset.card_filter _ _)
  -- no 4-vertex path outside U
  have F0 : ∀ a b c z : V, a ∉ U → b ∉ U → c ∉ U → z ∉ U → a ≠ b → a ≠ c → a ≠ z → b ≠ c →
      b ≠ z → c ≠ z → adj a b → adj b c → adj c z → False := by
    intro a b c z ha hb hc hz hab hac haz hbc hbz hcz h1 h2 h3
    have hQ : ∀ l, ∀ Q' ∈ P, ∀ l', ![a, b, c, z] l ≠ Q' l' := by
      intro l Q' hQ' l' heq
      exact fin4_cases (fun l => ![a, b, c, z] l ∈ U → False) ha hb hc hz l
        ((hUdef _).mpr ⟨Q', hQ', l', heq.symm⟩)
    obtain ⟨⟨g1, g2⟩, hnot⟩ := insert_good adj P ![a, b, c, z] hpath hdisj
      ⟨inj4 hab hac haz hbc hbz hcz, h1, h2, h3⟩ hQ
    have hle := hPmax (insert ![a, b, c, z] P) ⟨g1, g2⟩
    rw [Finset.card_insert_of_notMem hnot] at hle
    omega
  -- helper to apply bipartite K_{4,4} split on a single path Q ∈ P
  have split_one_path : ∀ (Q : Fin 4 → V), Q ∈ P → ∀ (x : Fin 4 → V), Function.Injective x →
      (∀ j, x j ∈ X ∧ x j ∉ U) →
      (∃ a b a' b' c z c' z' : Fin 4, a ≠ b ∧ a ≠ a' ∧ a ≠ b' ∧ b ≠ a' ∧ b ≠ b' ∧ a' ≠ b' ∧
        c ≠ z ∧ c ≠ c' ∧ c ≠ z' ∧ z ≠ c' ∧ z ≠ z' ∧ c' ≠ z' ∧
        Q c ∈ nb (x a) ∧ Q c ∈ nb (x b) ∧ Q z ∈ nb (x b) ∧
        Q c' ∈ nb (x a') ∧ Q c' ∈ nb (x b') ∧ Q z' ∈ nb (x b')) → False := by
    intro Q hQ x hx hfresh hex
    obtain ⟨hQinj, -, -, -⟩ := hpath Q hQ
    obtain ⟨a, b, a', b', c, z, c', z', hab, haa', hab', hba', hbb', ha'b', hcz, hcc', hcz',
        hzc', hzz', hc'z', B1, B2, B3, B4, B5, B6⟩ := hex
    have hxU : ∀ j, x j ∉ U := fun j => (hfresh j).2
    have hQU : ∀ l, Q l ∈ U := fun l => (hUdef _).mpr ⟨Q, hQ, l, rfl⟩
    have hxQ : ∀ j l, x j ≠ Q l := fun j l h => hxU j (h ▸ hQU l)
    have ix : ∀ {j j' : Fin 4}, j ≠ j' → x j ≠ x j' := fun h e => h (hx e)
    have iQ : ∀ {l l' : Fin 4}, l ≠ l' → Q l ≠ Q l' := fun h e => h (hQinj e)
    have hpath0 : ∀ Q' ∈ P.erase Q, Function.Injective Q' ∧ adj (Q' 0) (Q' 1) ∧
        adj (Q' 1) (Q' 2) ∧ adj (Q' 2) (Q' 3) :=
      fun Q' h => hpath Q' (Finset.mem_of_mem_erase h)
    have hdisj0 : ∀ Q1 ∈ P.erase Q, ∀ Q2 ∈ P.erase Q, ∀ l l' : Fin 4,
        Q1 l = Q2 l' → Q1 = Q2 :=
      fun Q1 h1 Q2 h2 => hdisj Q1 (Finset.mem_of_mem_erase h1) Q2 (Finset.mem_of_mem_erase h2)
    have ox : ∀ j, ∀ Q' ∈ P.erase Q, ∀ l', x j ≠ Q' l' := fun j Q' h l' e =>
      hxU j ((hUdef _).mpr ⟨Q', Finset.mem_of_mem_erase h, l', e.symm⟩)
    have oQ : ∀ l, ∀ Q' ∈ P.erase Q, ∀ l', Q l ≠ Q' l' := fun l Q' h l' e =>
      (Finset.ne_of_mem_erase h) (hdisj Q hQ Q' (Finset.mem_of_mem_erase h) l l' e).symm
    obtain ⟨⟨p1, d1⟩, n1⟩ := insert_good adj (P.erase Q) ![x a', Q c', x b', Q z']
      hpath0 hdisj0
      ⟨inj4 (hxQ _ _) (ix ha'b') (hxQ _ _) (hxQ _ _).symm (iQ hc'z') (hxQ _ _),
        hnb _ (hfresh a').1 _ B4, hsym _ _ (hnb _ (hfresh b').1 _ B5),
        hnb _ (hfresh b').1 _ B6⟩
      (fin4_cases _ (ox a') (oQ c') (ox b') (oQ z'))
    obtain ⟨⟨p2, d2⟩, n2⟩ := insert_good adj
      (insert ![x a', Q c', x b', Q z'] (P.erase Q)) ![x a, Q c, x b, Q z] p1 d1
      ⟨inj4 (hxQ _ _) (ix hab) (hxQ _ _) (hxQ _ _).symm (iQ hcz) (hxQ _ _),
        hnb _ (hfresh a).1 _ B1, hsym _ _ (hnb _ (hfresh b).1 _ B2),
        hnb _ (hfresh b).1 _ B3⟩
      (by
        intro l Q' hQ'
        rcases Finset.mem_insert.mp hQ' with h | h
        · rw [h]
          revert l
          refine fin4_cases _ ?_ ?_ ?_ ?_
          · exact fin4_cases _ (ix haa') (hxQ _ _) (ix hab') (hxQ _ _)
          · exact fin4_cases _ (hxQ _ _).symm (iQ hcc') (hxQ _ _).symm (iQ hcz')
          · exact fin4_cases _ (ix hba') (hxQ _ _) (ix hbb') (hxQ _ _)
          · exact fin4_cases _ (hxQ _ _).symm (iQ hzc') (hxQ _ _).symm (iQ hzz')
        · revert l
          exact fin4_cases _ (ox a Q' h) (oQ c Q' h) (ox b Q' h) (oQ z Q' h))
    have hle := hPmax _ ⟨p2, d2⟩
    rw [Finset.card_insert_of_notMem n2, Finset.card_insert_of_notMem n1,
      Finset.card_erase_of_mem hQ] at hle
    have hpos : 0 < P.card := Finset.card_pos.mpr ⟨Q, hQ⟩
    omega
  -- Triangles outside U touching X \ U
  let isTri : V → Prop := fun v =>
    ∃ y1 y2 : V, y1 ∉ U ∧ y2 ∉ U ∧ y1 ≠ y2 ∧ adj v y1 ∧ adj v y2 ∧ adj y1 y2
  obtain ⟨T, hT⟩ : ∃ T : Finset V, ∀ v, v ∈ T ↔ (v ∈ X ∧ v ∉ U ∧ isTri v) :=
    ⟨X.filter (fun v => v ∉ U ∧ isTri v), fun v => by simp⟩
  have htri_ch : ∀ v : V, ∃ p : V × V, v ∈ T →
      p.1 ∉ U ∧ p.2 ∉ U ∧ p.1 ≠ p.2 ∧ adj v p.1 ∧ adj v p.2 ∧ adj p.1 p.2 := by
    intro v
    by_cases hv : v ∈ T
    · obtain ⟨-, -, y1, y2, h1, h2, h3, h4, h5, h6⟩ := (hT v).mp hv
      exact ⟨(y1, y2), fun _ => ⟨h1, h2, h3, h4, h5, h6⟩⟩
    · exact ⟨(v, v), fun h => absurd h hv⟩
  choose triP htriP using htri_ch
  let triSet : V → Finset V := fun v => {v, (triP v).1, (triP v).2}
  have tri_iso : ∀ v ∈ T, ∀ a ∈ triSet v, ∀ z, z ∉ U → adj a z → z ∈ triSet v := by
    intro v hv a ha z hzU haz
    obtain ⟨_, hvU, _⟩ := (hT v).mp hv
    obtain ⟨hy1U, hy2U, hy12, hvy1, hvy2, hy1y2⟩ := htriP v hv
    have hvy1_ne := ne_of_adj _ _ hvy1
    have hvy2_ne := ne_of_adj _ _ hvy2
    by_contra hz
    simp only [triSet, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    rcases hz with ⟨hzv, hzy1, hzy2⟩
    simp only [triSet, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with ha0 | ha1 | ha2
    · rw [ha0] at haz
      exact F0 z v (triP v).1 (triP v).2 hzU hvU hy1U hy2U hzv hzy1 hzy2
        hvy1_ne hvy2_ne hy12 (hsym _ _ haz) hvy1 hy1y2
    · rw [ha1] at haz
      exact F0 z (triP v).1 v (triP v).2 hzU hy1U hvU hy2U hzy1 hzv hzy2
        hvy1_ne.symm hy12 hvy2_ne (hsym _ _ haz) (hsym _ _ hvy1) hvy2
    · rw [ha2] at haz
      exact F0 z (triP v).2 v (triP v).1 hzU hy2U hvU hy1U hzy2 hzv hzy1
        hvy2_ne.symm hy12.symm hvy1_ne (hsym _ _ haz) (hsym _ _ hvy2) hvy1
  have tri_out_le : ∀ v ∈ T, (out v).card ≤ 2 := by
    intro v hv
    obtain ⟨hvX, _, _⟩ := (hT v).mp hv
    have hsub : out v ⊆ {(triP v).1, (triP v).2} := by
      intro z hz
      obtain ⟨hznb, hzU⟩ := (hout v z).mp hz
      have havz := hnb v hvX z hznb
      have hmem := tri_iso v hv v (by simp [triSet]) z hzU havz
      simp only [triSet, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
      rcases hmem with rfl | h1 | h2
      · exact absurd havz (hirr z)
      · exact Or.inl h1
      · exact Or.inr h2
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have tri_disj : ∀ v ∈ T, ∀ v' ∈ T, triSet v ≠ triSet v' → Disjoint (triSet v) (triSet v') := by
    intro v hv v' hv' hne
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    apply hne
    have sub_one : ∀ u1 ∈ T, ∀ u2 ∈ T, a ∈ triSet u1 → a ∈ triSet u2 → triSet u2 ⊆ triSet u1 := by
      intro u1 hu1 u2 hu2 hau1 hau2 w hw
      by_cases hwa : w = a
      · rw [hwa]
        exact hau1
      · obtain ⟨_, hu2U, _⟩ := (hT u2).mp hu2
        obtain ⟨h1U, h2U, _, e01, e02, e12⟩ := htriP u2 hu2
        have hwU : w ∉ U := by
          simp only [triSet, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;> assumption
        have haw : adj a w := by
          simp only [triSet, Finset.mem_insert, Finset.mem_singleton] at hau2 hw
          rcases hau2 with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
          · exact absurd rfl hwa
          · exact e01
          · exact e02
          · exact hsym _ _ e01
          · exact absurd rfl hwa
          · exact e12
          · exact hsym _ _ e02
          · exact hsym _ _ e12
          · exact absurd rfl hwa
        exact tri_iso u1 hu1 a hau1 w hwU haw
    exact Finset.Subset.antisymm (sub_one v' hv' v hv ha2 ha1) (sub_one v hv v' hv' ha1 ha2)
  have hTcard : T.card ≤ 3 * (k - 1) := by
    let TFam : Finset (Finset V) := T.image triSet
    have hTFam_le : TFam.card ≤ k - 1 := by
      by_contra hbig
      obtain ⟨C, hCinj, hCmem⟩ := emb_of_card TFam k (by omega)
      have hCorig : ∀ j : Fin k, ∃ v ∈ T, triSet v = C j := by
        intro j
        obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp (hCmem j)
        exact ⟨v, hv, heq⟩
      choose tv htv using hCorig
      have htv_inU : ∀ j : Fin k, k ≤ (inU (tv j)).card := by
        intro j
        have h1 := hinU_deg (tv j) ((hT _).mp (htv j).1).1
        have h2 := tri_out_le (tv j) (htv j).1
        omega
      obtain ⟨u, huinj, humem⟩ := greedy_emb k (fun j => inU (tv j)) htv_inU
      let Qnew : Fin k → (Fin 4 → V) :=
        fun j => ![u j, tv j, (triP (tv j)).1, (triP (tv j)).2]
      have hQnew_path : ∀ j : Fin k, Function.Injective (Qnew j) ∧
          adj (Qnew j 0) (Qnew j 1) ∧ adj (Qnew j 1) (Qnew j 2) ∧ adj (Qnew j 2) (Qnew j 3) := by
        intro j
        obtain ⟨hvX, hvU, _⟩ := (hT _).mp (htv j).1
        obtain ⟨hy1U, hy2U, hy12, hvy1, hvy2, hy1y2⟩ := htriP (tv j) (htv j).1
        obtain ⟨hunb, huU⟩ := (hinU _ _).mp (humem j)
        have huv := hsym _ _ (hnb _ hvX _ hunb)
        refine ⟨inj4 (fun e => hvU (e ▸ huU)) (fun e => hy1U (e ▸ huU))
          (fun e => hy2U (e ▸ huU)) (ne_of_adj _ _ hvy1) (ne_of_adj _ _ hvy2) hy12,
          huv, hvy1, hy1y2⟩
      have hQnew_joint : ∀ j j' : Fin k, ∀ l l' : Fin 4, Qnew j l = Qnew j' l' → j = j' := by
        intro j j' l l' heq
        have huU : ∀ r : Fin k, Qnew r 0 ∈ U := fun r => ((hinU _ _).mp (humem r)).2
        have hnotU : ∀ r : Fin k, ∀ s : Fin 4, s ≠ 0 → Qnew r s ∉ U := by
          intro r s hs
          obtain ⟨_, hvU, _⟩ := (hT _).mp (htv r).1
          obtain ⟨hy1U, hy2U, _, _, _, _⟩ := htriP (tv r) (htv r).1
          fin_cases s
          · exact absurd rfl hs
          · exact hvU
          · exact hy1U
          · exact hy2U
        by_cases hl0 : l = 0
        · by_cases hl'0 : l' = 0
          · rw [hl0, hl'0] at heq
            exact huinj heq
          · exfalso
            apply hnotU j' l' hl'0
            rw [← heq, hl0]
            exact huU j
        · by_cases hl'0 : l' = 0
          · exfalso
            apply hnotU j l hl0
            rw [heq, hl'0]
            exact huU j'
          · have hm1 : Qnew j l ∈ triSet (tv j) := by
              fin_cases l
              · exact absurd rfl hl0
              · simp [Qnew, triSet]
              · simp [Qnew, triSet]
              · simp [Qnew, triSet]
            have hm2 : Qnew j' l' ∈ triSet (tv j') := by
              fin_cases l'
              · exact absurd rfl hl'0
              · simp [Qnew, triSet]
              · simp [Qnew, triSet]
              · simp [Qnew, triSet]
            rw [heq] at hm1
            by_contra hjj'
            have hneC : triSet (tv j) ≠ triSet (tv j') := by
              rw [(htv j).2, (htv j').2]
              exact fun e => hjj' (hCinj e)
            exact Finset.disjoint_left.mp (tri_disj _ (htv j).1 _ (htv j').1 hneC) hm1 hm2
      have hQnew_inj : Function.Injective Qnew := by
        intro j j' h
        exact hQnew_joint j j' 0 0 (congrFun h 0)
      let P' : Finset (Fin 4 → V) := Finset.univ.image Qnew
      have hP'good : (∀ Q ∈ P', Function.Injective Q ∧ adj (Q 0) (Q 1) ∧ adj (Q 1) (Q 2) ∧
            adj (Q 2) (Q 3)) ∧
          (∀ Q ∈ P', ∀ Q' ∈ P', ∀ l l' : Fin 4, Q l = Q' l' → Q = Q') := by
        refine ⟨?_, ?_⟩
        · intro Q hQ
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hQ
          exact hQnew_path j
        · intro Q hQ Q' hQ' l l' heq
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hQ
          obtain ⟨j', _, rfl⟩ := Finset.mem_image.mp hQ'
          rw [hQnew_joint j j' l l' heq]
      have hle := hPmax P' hP'good
      have hP'card : P'.card = k := by
        rw [Finset.card_image_of_injective _ hQnew_inj, Finset.card_univ, Fintype.card_fin]
      omega
    have hTsub : T ⊆ TFam.biUnion id := by
      intro v hv
      exact Finset.mem_biUnion.mpr ⟨triSet v, Finset.mem_image_of_mem _ hv, by simp [triSet]⟩
    calc T.card ≤ (TFam.biUnion id).card := Finset.card_le_card hTsub
      _ ≤ ∑ C ∈ TFam, C.card := Finset.card_biUnion_le
      _ ≤ ∑ _C ∈ TFam, 3 := Finset.sum_le_sum (fun C hC => by
          obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hC
          exact Finset.card_le_three)
      _ = 3 * TFam.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 3 * (k - 1) := Nat.mul_le_mul_left 3 hTFam_le
  -- Non-triangular fresh vertices and N01
  obtain ⟨N01, hN01⟩ : ∃ N01 : Finset V, ∀ v, v ∈ N01 ↔ (v ∈ X ∧ v ∉ U ∧ (out v).card ≤ 1) :=
    ⟨X.filter (fun v => v ∉ U ∧ (out v).card ≤ 1), fun v => by simp⟩
  obtain ⟨S2, hS2⟩ : ∃ S2 : Finset V,
      ∀ v, v ∈ S2 ↔ (v ∈ X ∧ v ∉ U ∧ ¬ isTri v ∧ 2 ≤ (out v).card) :=
    ⟨X.filter (fun v => v ∉ U ∧ ¬ isTri v ∧ 2 ≤ (out v).card), fun v => by simp⟩
  obtain ⟨L, hL⟩ : ∃ L : Finset V, ∀ u, u ∈ L ↔ (u ∉ X ∧ u ∉ U ∧ σ u ∈ U) :=
    ⟨Finset.univ.filter (fun u => u ∉ X ∧ u ∉ U ∧ σ u ∈ U), fun u => by simp⟩
  obtain ⟨UW, hUW⟩ : ∃ UW : Finset V, ∀ u, u ∈ UW ↔ (u ∈ U ∧ u ∉ X) :=
    ⟨U.filter (fun u => u ∉ X), fun u => by simp⟩
  obtain ⟨UX, hUX⟩ : ∃ UX : Finset V, ∀ u, u ∈ UX ↔ (u ∈ U ∧ u ∈ X) :=
    ⟨U.filter (fun u => u ∈ X), fun u => by simp⟩
  have pick1 : ∀ (A : Finset V), 2 ≤ A.card → ∀ p : V, ∃ y ∈ A, y ≠ p := by
    intro A hA p
    by_contra hno
    push Not at hno
    have hsub : A ⊆ {p} := fun y hy => Finset.mem_singleton.mpr (hno y hy)
    have h1 := Finset.card_le_card hsub
    simp at h1
    omega
  have C2' : ∀ v ∈ S2, out v ⊆ L ∪ N01 := by
    intro v hv u hu
    obtain ⟨hvX, hvU, hntri, hv2⟩ := (hS2 v).mp hv
    obtain ⟨hunb, huU⟩ := (hout v u).mp hu
    have avu := hnb v hvX u hunb
    obtain ⟨y, hy, hyu⟩ := pick1 (out v) hv2 u
    obtain ⟨hynb, hyU⟩ := (hout v y).mp hy
    have avy := hnb v hvX y hynb
    have hnuy : ¬ adj u y := fun auy => hntri ⟨u, y, huU, hyU, hyu.symm, avu, avy, auy⟩
    by_cases huX : u ∈ X
    · apply Finset.mem_union_right
      refine (hN01 u).mpr ⟨huX, huU, ?_⟩
      by_contra h2
      obtain ⟨z, hz, hzv⟩ := pick1 (out u) (by omega) v
      obtain ⟨hznb, hzU⟩ := (hout u z).mp hz
      have auz := hnb u huX z hznb
      have hzy : z ≠ y := fun e => hnuy (e ▸ auz)
      exact F0 z u v y hzU huU hvU hyU (ne_of_adj _ _ auz).symm hzv hzy
        (ne_of_adj _ _ avu).symm hyu.symm (ne_of_adj _ _ avy)
        (hsym _ _ auz) (hsym _ _ avu) avy
    · apply Finset.mem_union_left
      refine (hL u).mpr ⟨huX, huU, ?_⟩
      by_contra hσU
      have a_uσ := hσadj u huX
      have hyσ : y ≠ σ u := fun e => hnuy (e ▸ a_uσ)
      have hvσ : v ≠ σ u := fun e => hσW u huX (e ▸ hvX)
      exact F0 y v u (σ u) hyU hvU huU hσU (ne_of_adj _ _ avy).symm hyu hyσ
        (ne_of_adj _ _ avu) hvσ (ne_of_adj _ _ a_uσ) (hsym _ _ avy) avu a_uσ
  have C3' : ∀ v ∈ S2, ∀ v' ∈ S2, v ≠ v' → Disjoint (out v) (out v') := by
    intro v hv v' hv' hne
    rw [Finset.disjoint_left]
    intro u hu hu'
    obtain ⟨hvX, hvU, hntri, _⟩ := (hS2 v).mp hv
    obtain ⟨hvX', hvU', _, hv2'⟩ := (hS2 v').mp hv'
    obtain ⟨hunb, huU⟩ := (hout v u).mp hu
    obtain ⟨hunb', _⟩ := (hout v' u).mp hu'
    have avu := hnb v hvX u hunb
    have av'u := hnb v' hvX' u hunb'
    have hnvv' : ¬ adj v v' := fun avv' =>
      hntri ⟨v', u, hvU', huU, (ne_of_adj _ _ av'u), avv', avu, av'u⟩
    obtain ⟨y', hy', hy'u⟩ := pick1 (out v') hv2' u
    obtain ⟨hy'nb, hy'U⟩ := (hout v' y').mp hy'
    have av'y' := hnb v' hvX' y' hy'nb
    have hy'v : y' ≠ v := fun e => hnvv' (hsym _ _ (e ▸ av'y'))
    exact F0 v u v' y' hvU huU hvU' hy'U (ne_of_adj _ _ avu) hne hy'v.symm
      (ne_of_adj _ _ av'u).symm hy'u.symm (ne_of_adj _ _ av'y')
      avu (hsym _ _ av'u) av'y'
  have hLcard : L.card ≤ UW.card := by
    have hinj : Set.InjOn σ (L : Set V) := by
      intro u hu u' hu' e
      have h1 := ((hL u).mp (Finset.mem_coe.mp hu)).1
      have h2 := ((hL u').mp (Finset.mem_coe.mp hu')).1
      calc u = σ (σ u) := (hσσ u h1).symm
        _ = σ (σ u') := by rw [e]
        _ = u' := hσσ u' h2
    rw [← Finset.card_image_of_injOn hinj]
    apply Finset.card_le_card
    intro y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨h1, -, h3⟩ := (hL u).mp hu
    exact (hUW _).mpr ⟨h3, hσW u h1⟩
  have hS2_bound : 2 * S2.card ≤ UW.card + N01.card := by
    have h1 : (S2.biUnion out).card = ∑ v ∈ S2, (out v).card := Finset.card_biUnion C3'
    have h2 : S2.card • 2 ≤ ∑ v ∈ S2, (out v).card :=
      Finset.card_nsmul_le_sum S2 (fun v => (out v).card) 2
        (fun v hv => ((hS2 v).mp hv).2.2.2)
    have h3 : S2.biUnion out ⊆ L ∪ N01 := by
      intro u hu
      obtain ⟨v, hv, huv⟩ := Finset.mem_biUnion.mp hu
      exact C2' v hv huv
    have h4 := Finset.card_le_card h3
    have h5 := Finset.card_union_le L N01
    simp only [smul_eq_mul] at h2
    omega
  have hXpart : X.card ≤ UX.card + T.card + S2.card + N01.card := by
    have hsub : X ⊆ UX ∪ T ∪ S2 ∪ N01 := by
      intro v hv
      by_cases hvU : v ∈ U
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ ((hUX v).mpr ⟨hvU, hv⟩)))
      · by_cases h1 : (out v).card ≤ 1
        · exact Finset.mem_union_right _ ((hN01 v).mpr ⟨hv, hvU, h1⟩)
        · by_cases htri : isTri v
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ ((hT v).mpr ⟨hv, hvU, htri⟩)))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              ((hS2 v).mpr ⟨hv, hvU, htri, by omega⟩))
    have c1 := Finset.card_le_card hsub
    have c2 := Finset.card_union_le (UX ∪ T ∪ S2) N01
    have c3 := Finset.card_union_le (UX ∪ T) S2
    have c4 := Finset.card_union_le UX T
    omega
  have hUsplit : UX.card + UW.card ≤ U.card := by
    have hdj : Disjoint UX UW := by
      rw [Finset.disjoint_left]
      intro u h1 h2
      exact ((hUW u).mp h2).2 ((hUX u).mp h1).2
    rw [← Finset.card_union_of_disjoint hdj]
    apply Finset.card_le_card
    intro u hu
    rcases Finset.mem_union.mp hu with h | h
    · exact ((hUX u).mp h).1
    · exact ((hUW u).mp h).1
  have hN01_card : 5 * k + 3 ≤ N01.card := by omega
  -- Every v ∈ N01 hits some path Q1 v ∈ P in at least 3 vertices
  have hQ1_ex : ∀ v : V, ∃ Q : Fin 4 → V, v ∈ N01 →
      Q ∈ P ∧ 3 ≤ ∑ l : Fin 4, (if Q l ∈ nb v then 1 else 0 : ℕ) := by
    intro v
    by_cases hv : v ∈ N01
    · obtain ⟨hvX, _, hv1⟩ := (hN01 v).mp hv
      have h1 := hinU_deg v hvX
      have h2 := hinU_sum v
      have hsum : 2 * k - 1 ≤ ∑ Q ∈ P, ∑ l : Fin 4, (if Q l ∈ nb v then 1 else 0 : ℕ) := by
        omega
      have hex : ∃ Q ∈ P, 3 ≤ ∑ l : Fin 4, (if Q l ∈ nb v then 1 else 0 : ℕ) := by
        by_contra hno
        push Not at hno
        have hle := Finset.sum_le_card_nsmul P
          (fun Q => ∑ l : Fin 4, (if Q l ∈ nb v then 1 else 0 : ℕ)) 2
          (fun Q hQ => Nat.le_of_lt_succ (hno Q hQ))
        simp only [smul_eq_mul] at hle
        omega
      obtain ⟨Q, hQ, hQ3⟩ := hex
      exact ⟨Q, fun _ => ⟨hQ, hQ3⟩⟩
    · exact ⟨fun _ => v, fun h => absurd h hv⟩
  choose Q1 hQ1 using hQ1_ex
  let B : (Fin 4 → V) → Finset V := fun Q => N01.filter (fun v => Q1 v = Q)
  let Plight : Finset (Fin 4 → V) := P.filter (fun Q => (B Q).card ≤ 3)
  let Pheavy : Finset (Fin 4 → V) := P.filter (fun Q => 4 ≤ (B Q).card)
  let Nheavy : Finset V := Pheavy.biUnion B
  have hNheavy_card : 2 * k + 6 ≤ Nheavy.card := by
    have hsub : N01 ⊆ Plight.biUnion B ∪ Nheavy := by
      intro v hv
      have hQP := (hQ1 v hv).1
      by_cases h4 : 4 ≤ (B (Q1 v)).card
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨Q1 v, Finset.mem_filter.mpr ⟨hQP, h4⟩,
            Finset.mem_filter.mpr ⟨hv, rfl⟩⟩)
      · exact Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨Q1 v, Finset.mem_filter.mpr ⟨hQP, by omega⟩,
            Finset.mem_filter.mpr ⟨hv, rfl⟩⟩)
    have hlight : (Plight.biUnion B).card ≤ 3 * P.card := by
      calc (Plight.biUnion B).card ≤ ∑ Q ∈ Plight, (B Q).card := Finset.card_biUnion_le
        _ ≤ ∑ _Q ∈ Plight, 3 := Finset.sum_le_sum (fun Q hQ => (Finset.mem_filter.mp hQ).2)
        _ = 3 * Plight.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ 3 * P.card := Nat.mul_le_mul_left 3 (Finset.card_filter_le _ _)
    have c1 := Finset.card_le_card hsub
    have c2 := Finset.card_union_le (Plight.biUnion B) Nheavy
    omega
  -- On every heavy path Q ∈ Pheavy, all v ∈ B Q miss the same index mStar Q and have out v = ∅
  have hheavy_struct : ∀ Q ∈ Pheavy, ∃ m : Fin 4,
      (∀ v ∈ B Q, Q m ∉ nb v ∧ (∀ l : Fin 4, l ≠ m → Q l ∈ nb v) ∧ (out v).card = 0) := by
    intro Q hQheavy
    obtain ⟨hQP, hB4⟩ := Finset.mem_filter.mp hQheavy
    -- First, no v0 ∈ B Q can connect to all 4 vertices of Q
    have hno4 : ∀ v0 ∈ B Q, ∃ l : Fin 4, Q l ∉ nb v0 := by
      intro v0 hv0
      by_contra hall
      push Not at hall
      have herase : 3 ≤ ((B Q).erase v0).card := by
        rw [Finset.card_erase_of_mem hv0]
        omega
      obtain ⟨y, hyinj, hymem⟩ := emb_of_card ((B Q).erase v0) 3 herase
      let x : Fin 4 → V := ![v0, y 0, y 1, y 2]
      have hxinj : Function.Injective x := by
        have hne0 : ∀ j : Fin 3, v0 ≠ y j :=
          fun j e => (Finset.ne_of_mem_erase (hymem j)) e.symm
        exact inj4 (hne0 0) (hne0 1) (hne0 2)
          (fun e => absurd (hyinj e) (by decide))
          (fun e => absurd (hyinj e) (by decide))
          (fun e => absurd (hyinj e) (by decide))
      have hxfresh : ∀ j : Fin 4, x j ∈ X ∧ x j ∉ U := by
        have hv0N := (Finset.mem_filter.mp hv0).1
        have hyN : ∀ j : Fin 3, y j ∈ N01 :=
          fun j => (Finset.mem_filter.mp (Finset.mem_of_mem_erase (hymem j))).1
        exact fin4_cases _ ⟨((hN01 _).mp hv0N).1, ((hN01 _).mp hv0N).2.1⟩
          ⟨((hN01 _).mp (hyN 0)).1, ((hN01 _).mp (hyN 0)).2.1⟩
          ⟨((hN01 _).mp (hyN 1)).1, ((hN01 _).mp (hyN 1)).2.1⟩
          ⟨((hN01 _).mp (hyN 2)).1, ((hN01 _).mp (hyN 2)).2.1⟩
      have hcnt0 : ∑ l : Fin 4, (if Q l ∈ nb v0 then 1 else 0 : ℕ) = 4 := by
        simp [hall]
      have hcnty : ∀ j : Fin 3, 3 ≤ ∑ l : Fin 4, (if Q l ∈ nb (y j) then 1 else 0 : ℕ) := by
        intro j
        have hmemB := Finset.mem_of_mem_erase (hymem j)
        obtain ⟨hyN, hyQ⟩ := Finset.mem_filter.mp hmemB
        have h3 := (hQ1 (y j) hyN).2
        rwa [hyQ] at h3
      have h13 : 13 ≤ ∑ j : Fin 4, ∑ l : Fin 4, (if Q l ∈ nb (x j) then 1 else 0 : ℕ) := by
        rw [Fin.sum_univ_four]
        have c0 : x 0 = v0 := rfl
        have c1 : x 1 = y 0 := rfl
        have c2 : x 2 = y 1 := rfl
        have c3 : x 3 = y 2 := rfl
        rw [c0, c1, c2, c3, hcnt0]
        have b0 := hcnty 0
        have b1 := hcnty 1
        have b2 := hcnty 2
        omega
      exact split_one_path Q hQP x hxinj hxfresh
        (k44 (fun j l => Q l ∈ nb (x j)) (fun j l => if Q l ∈ nb (x j) then 1 else 0)
          (fun j l => by split_ifs <;> omega)
          (fun j l h => by
            by_contra hc
            rw [if_neg hc] at h
            omega)
          h13)
    choose mIdx hmIdx using fun (v : V) (hv : v ∈ B Q) => hno4 v hv
    have hmIdx_other : ∀ (v : V) (hv : v ∈ B Q) (l : Fin 4), l ≠ mIdx v hv → Q l ∈ nb v := by
      intro v hv l hne
      obtain ⟨hvN, hvQ⟩ := Finset.mem_filter.mp hv
      have h3 := (hQ1 v hvN).2
      rw [hvQ] at h3
      exact fin4_three_of_sum (fun x => Q x ∈ nb v) h3 (mIdx v hv) l (hmIdx v hv) hne
    -- All v ∈ B Q have the same mIdx
    obtain ⟨v_base, hv_base⟩ := Finset.card_pos.mp (by omega : 0 < (B Q).card)
    let m0 := mIdx v_base hv_base
    have hsame_m : ∀ (v : V) (hv : v ∈ B Q), mIdx v hv = m0 := by
      intro v hv
      by_contra hdiff
      have hv_ne : v ≠ v_base := fun e => by
        subst e
        exact hdiff rfl
      have hrem : 2 ≤ ((B Q \ {v, v_base})).card := by
        have hsub : {v, v_base} ⊆ B Q := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hv
          · rw [Finset.mem_singleton.mp hz']
            exact hv_base
        have h1 := Finset.card_sdiff_add_card_eq_card hsub
        have h2 := Finset.card_pair hv_ne
        omega
      obtain ⟨y, hyinj, hymem⟩ := emb_of_card (B Q \ {v, v_base}) 2 hrem
      have hyB : ∀ j : Fin 2, y j ∈ B Q := fun j => (Finset.mem_sdiff.mp (hymem j)).1
      have hyne : ∀ j : Fin 2, y j ≠ v ∧ y j ≠ v_base := by
        intro j
        have hnot := (Finset.mem_sdiff.mp (hymem j)).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact hnot
      let x : Fin 4 → V := ![v, v_base, y 0, y 1]
      let mf : Fin 4 → Fin 4 := ![mIdx v hv, m0, mIdx (y 0) (hyB 0), mIdx (y 1) (hyB 1)]
      have hxinj : Function.Injective x :=
        inj4 hv_ne (hyne 0).1.symm (hyne 1).1.symm (hyne 0).2.symm (hyne 1).2.symm
          (fun e => absurd (hyinj e) (by decide))
      have hxB : ∀ j : Fin 4, x j ∈ B Q :=
        fin4_cases _ hv hv_base (hyB 0) (hyB 1)
      have hxfresh : ∀ j : Fin 4, x j ∈ X ∧ x j ∉ U := by
        intro j
        have hN := (Finset.mem_filter.mp (hxB j)).1
        exact ⟨((hN01 _).mp hN).1, ((hN01 _).mp hN).2.1⟩
      have hBmf : ∀ j l : Fin 4, l ≠ mf j → Q l ∈ nb (x j) := by
        intro j
        fin_cases j
        · exact hmIdx_other v hv
        · exact hmIdx_other v_base hv_base
        · exact hmIdx_other (y 0) (hyB 0)
        · exact hmIdx_other (y 1) (hyB 1)
      exact split_one_path Q hQP x hxinj hxfresh (k44_diff_miss _ mf hBmf hdiff)
    -- Finally, every v2 ∈ B Q must have (out v2).card = 0
    refine ⟨m0, fun v2 hv2 => ⟨?_, ?_, ?_⟩⟩
    · have h := hmIdx v2 hv2
      rwa [hsame_m v2 hv2] at h
    · intro l hl
      exact hmIdx_other v2 hv2 l (by rwa [hsame_m v2 hv2])
    · by_contra hout_pos
      obtain ⟨y2, hy2⟩ := Finset.card_pos.mp (by omega : 0 < (out v2).card)
      obtain ⟨hy2nb, hy2U⟩ := (hout v2 y2).mp hy2
      have hv2N := (Finset.mem_filter.mp hv2).1
      have hv2X := ((hN01 _).mp hv2N).1
      have hv2U := ((hN01 _).mp hv2N).2.1
      have av2y2 := hnb v2 hv2X y2 hy2nb
      have hy2v2 : y2 ≠ v2 := (ne_of_adj _ _ av2y2).symm
      have nu : ∀ {z u : V}, z ∉ U → u ∈ U → z ≠ u := fun hz hu e => hz (e ▸ hu)
      have un : ∀ {u z : V}, u ∈ U → z ∉ U → u ≠ z := fun hu hz e => hz (e.symm ▸ hu)
      have hrem : 2 ≤ (B Q \ {v2, y2}).card := by
        have hsub_sd : B Q ⊆ {v2, y2} ∪ (B Q \ {v2, y2}) := by
          intro z hz
          by_cases h : z ∈ ({v2, y2} : Finset V)
          · exact Finset.mem_union_left _ h
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hz, h⟩)
        have h1 := Finset.card_le_card hsub_sd
        have h2 := Finset.card_union_le ({v2, y2} : Finset V) (B Q \ {v2, y2})
        have h3 : ({v2, y2} : Finset V).card ≤ 2 := Finset.card_le_two
        omega
      obtain ⟨w, hwinj, hwmem⟩ := emb_of_card (B Q \ {v2, y2}) 2 hrem
      have hwB : ∀ j : Fin 2, w j ∈ B Q := fun j => (Finset.mem_sdiff.mp (hwmem j)).1
      have hwne : ∀ j : Fin 2, w j ≠ v2 ∧ w j ≠ y2 := by
        intro j
        have hnot := (Finset.mem_sdiff.mp (hwmem j)).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact hnot
      obtain ⟨a0, c0, r0, _, hm0a, hm0c, hm0r, ha0c, ha0r, hc0r, hstep0⟩ := p4_three_nb m0
      obtain ⟨hQinj, q01, q12, q23⟩ := hpath Q hQP
      have adj_ma := p4_step_adj adj hsym Q q01 q12 q23 m0 a0 hstep0
      have iQ : ∀ {l l' : Fin 4}, l ≠ l' → Q l ≠ Q l' := fun h e => h (hQinj e)
      have hQU : ∀ l, Q l ∈ U := fun l => (hUdef _).mpr ⟨Q, hQP, l, rfl⟩
      have hwX : ∀ j : Fin 2, w j ∈ X ∧ w j ∉ U := by
        intro j
        have hN := (Finset.mem_filter.mp (hwB j)).1
        exact ⟨((hN01 _).mp hN).1, ((hN01 _).mp hN).2.1⟩
      have hpath0 : ∀ Q' ∈ P.erase Q, Function.Injective Q' ∧ adj (Q' 0) (Q' 1) ∧
          adj (Q' 1) (Q' 2) ∧ adj (Q' 2) (Q' 3) :=
        fun Q' h => hpath Q' (Finset.mem_of_mem_erase h)
      have hdisj0 : ∀ Q1' ∈ P.erase Q, ∀ Q2' ∈ P.erase Q, ∀ l l' : Fin 4,
          Q1' l = Q2' l' → Q1' = Q2' :=
        fun Q1' h1 Q2' h2 => hdisj Q1' (Finset.mem_of_mem_erase h1) Q2' (Finset.mem_of_mem_erase h2)
      have oQ : ∀ l, ∀ Q' ∈ P.erase Q, ∀ l', Q l ≠ Q' l' := fun l Q' h l' e =>
        (Finset.ne_of_mem_erase h) (hdisj Q hQP Q' (Finset.mem_of_mem_erase h) l l' e).symm
      have oOut : ∀ z, z ∉ U → ∀ Q' ∈ P.erase Q, ∀ l', z ≠ Q' l' := fun z hz Q' h l' e =>
        hz ((hUdef _).mpr ⟨Q', Finset.mem_of_mem_erase h, l', e.symm⟩)
      have w0a : adj (Q a0) (w 0) :=
        hsym _ _ (hnb _ (hwX 0).1 _ (hmIdx_other (w 0) (hwB 0) a0
          (by rw [hsame_m (w 0) (hwB 0)]; exact hm0a.symm)))
      have w0c : adj (w 0) (Q c0) :=
        hnb _ (hwX 0).1 _ (hmIdx_other (w 0) (hwB 0) c0
          (by rw [hsame_m (w 0) (hwB 0)]; exact hm0c.symm))
      have v2r : adj v2 (Q r0) :=
        hnb _ hv2X _ (hmIdx_other v2 hv2 r0 (by rw [hsame_m v2 hv2]; exact hm0r.symm))
      have w1r : adj (Q r0) (w 1) :=
        hsym _ _ (hnb _ (hwX 1).1 _ (hmIdx_other (w 1) (hwB 1) r0
          (by rw [hsame_m (w 1) (hwB 1)]; exact hm0r.symm)))
      obtain ⟨⟨p1, d1⟩, n1⟩ := insert_good adj (P.erase Q) ![Q m0, Q a0, w 0, Q c0]
        hpath0 hdisj0
        ⟨inj4 (iQ hm0a) (un (hQU m0) (hwX 0).2) (iQ hm0c)
          (un (hQU a0) (hwX 0).2) (iQ ha0c) (nu (hwX 0).2 (hQU c0)),
          adj_ma, w0a, w0c⟩
        (fin4_cases _ (oQ m0) (oQ a0) (oOut (w 0) (hwX 0).2) (oQ c0))
      obtain ⟨⟨p2, d2⟩, n2⟩ := insert_good adj
        (insert ![Q m0, Q a0, w 0, Q c0] (P.erase Q)) ![y2, v2, Q r0, w 1] p1 d1
        ⟨inj4 hy2v2 (nu hy2U (hQU r0)) (hwne 1).2.symm
          (nu hv2U (hQU r0)) (hwne 1).1.symm (un (hQU r0) (hwX 1).2),
          hsym _ _ av2y2, v2r, w1r⟩
        (by
          intro l Q' hQ'
          rcases Finset.mem_insert.mp hQ' with h | h
          · rw [h]
            revert l
            refine fin4_cases _ ?_ ?_ ?_ ?_
            · exact fin4_cases _ (nu hy2U (hQU m0)) (nu hy2U (hQU a0))
                (hwne 0).2.symm (nu hy2U (hQU c0))
            · exact fin4_cases _ (nu hv2U (hQU m0)) (nu hv2U (hQU a0))
                (hwne 0).1.symm (nu hv2U (hQU c0))
            · exact fin4_cases _ (iQ hm0r.symm) (iQ ha0r.symm)
                (un (hQU r0) (hwX 0).2) (iQ hc0r.symm)
            · exact fin4_cases _ (nu (hwX 1).2 (hQU m0))
                (nu (hwX 1).2 (hQU a0))
                (fun e => absurd (hwinj e.symm) (by decide))
                (nu (hwX 1).2 (hQU c0))
          · revert l
            exact fin4_cases _ (oOut y2 hy2U Q' h) (oOut v2 hv2U Q' h)
              (oQ r0 Q' h) (oOut (w 1) (hwX 1).2 Q' h))
      have hle := hPmax _ ⟨p2, d2⟩
      rw [Finset.card_insert_of_notMem n2, Finset.card_insert_of_notMem n1,
        Finset.card_erase_of_mem hQP] at hle
      have hpos : 0 < P.card := Finset.card_pos.mpr ⟨Q, hQP⟩
      omega
  choose mStar hmStar using fun (Q : Fin 4 → V) (hQ : Q ∈ Pheavy) => hheavy_struct Q hQ
  -- Every v ∈ Nheavy hits a second path Q2 v ∈ P.erase (Q1 v) in at least 3 vertices
  have hNheavy_info : ∀ v ∈ Nheavy, Q1 v ∈ Pheavy ∧ v ∈ B (Q1 v) := by
    intro v hv
    obtain ⟨Q, hQ, hvB⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨hvN, hvQ⟩ := Finset.mem_filter.mp hvB
    subst hvQ
    exact ⟨hQ, Finset.mem_filter.mpr ⟨hvN, rfl⟩⟩
  have hQ2_ex : ∀ (v : V), v ∈ Nheavy → ∃ Q' ∈ P.erase (Q1 v), ∃ m2 : Fin 4,
      ∀ l : Fin 4, l ≠ m2 → Q' l ∈ nb v := by
    intro v hv
    obtain ⟨hQ1h, hvB⟩ := hNheavy_info v hv
    have hvN := (Finset.mem_filter.mp hvB).1
    obtain ⟨hvX, _, _⟩ := (hN01 v).mp hvN
    obtain ⟨hm_miss, _, hout0⟩ := hmStar (Q1 v) hQ1h v hvB
    have hQ1P := (Finset.mem_filter.mp hQ1h).1
    have h1 := hinU_deg v hvX
    have h2 := hinU_sum v
    have hsum_all : 2 * k ≤ ∑ Q ∈ P, ∑ l : Fin 4, (if Q l ∈ nb v then 1 else 0 : ℕ) := by omega
    rw [← Finset.insert_erase hQ1P, Finset.sum_insert (Finset.notMem_erase _ _)] at hsum_all
    have hQ1_le3 : ∑ l : Fin 4, (if Q1 v l ∈ nb v then 1 else 0 : ℕ) ≤ 3 :=
      fin4_sum_le_three (fun l => Q1 v l ∈ nb v) (mStar (Q1 v) hQ1h) hm_miss
    have hsum_rest : 2 * k - 3 ≤
        ∑ Q ∈ P.erase (Q1 v), ∑ l : Fin 4, (if Q l ∈ nb v then 1 else 0 : ℕ) := by omega
    have hexQ' : ∃ Q' ∈ P.erase (Q1 v),
        3 ≤ ∑ l : Fin 4, (if Q' l ∈ nb v then 1 else 0 : ℕ) := by
      by_contra hno
      push Not at hno
      have hle := Finset.sum_le_card_nsmul (P.erase (Q1 v))
        (fun Q' => ∑ l : Fin 4, (if Q' l ∈ nb v then 1 else 0 : ℕ)) 2
        (fun Q' hQ' => Nat.le_of_lt_succ (hno Q' hQ'))
      have herase_card : (P.erase (Q1 v)).card = P.card - 1 := Finset.card_erase_of_mem hQ1P
      have hPpos : 1 ≤ P.card := Finset.card_pos.mpr ⟨Q1 v, hQ1P⟩
      simp only [smul_eq_mul] at hle
      omega
    obtain ⟨Q', hQ', hQ'3⟩ := hexQ'
    by_cases hall4 : ∀ l : Fin 4, Q' l ∈ nb v
    · exact ⟨Q', hQ', 0, fun l _ => hall4 l⟩
    · push Not at hall4
      obtain ⟨m2, hm2⟩ := hall4
      exact ⟨Q', hQ', m2, fun l hne =>
        fin4_three_of_sum (fun x => Q' x ∈ nb v) hQ'3 m2 l hm2 hne⟩
  choose Q2 hQ2_mem m2 hm2_nb using fun (v : V) (hv : v ∈ Nheavy) => hQ2_ex v hv
  -- Pigeonhole on (Q2 v, decide ((m2 v).val < 2)) over Nheavy
  let tag : V → (Fin 4 → V) × Bool :=
    fun v => if hv : v ∈ Nheavy then (Q2 v hv, decide ((m2 v hv).val < 2)) else (fun _ => v, false)
  let Tgt : Finset ((Fin 4 → V) × Bool) := P ×ˢ (Finset.univ : Finset Bool)
  have hTgt_card : Tgt.card < Nheavy.card := by
    have hc : Tgt.card = P.card * 2 := by simp [Tgt]
    omega
  have hmaps : ∀ v ∈ Nheavy, tag v ∈ Tgt := by
    intro v hv
    simp only [tag, dif_pos hv, Tgt, Finset.mem_product, Finset.mem_univ, and_true]
    exact Finset.mem_of_mem_erase (hQ2_mem v hv)
  obtain ⟨v2, hv2, v3, hv3, hv23, htag_eq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hTgt_card hmaps
  simp only [tag, dif_pos hv2, dif_pos hv3, Prod.mk.injEq] at htag_eq
  obtain ⟨hQ2_eq, hbit_eq⟩ := htag_eq
  -- Replace Q_h := Q1 v3 and Q' := Q2 v2 by three disjoint P4s
  let Q_h := Q1 v3
  let Q' := Q2 v2 hv2
  obtain ⟨hQh_heavy, hv3B⟩ := hNheavy_info v3 hv3
  obtain ⟨hQhP, hB4⟩ := Finset.mem_filter.mp hQh_heavy
  change 4 ≤ (B Q_h).card at hB4
  have hQ'_erase : Q' ∈ P.erase Q_h := by
    change Q2 v2 hv2 ∈ P.erase (Q1 v3)
    rw [hQ2_eq]
    exact hQ2_mem v3 hv3
  have hQ'P : Q' ∈ P := Finset.mem_of_mem_erase hQ'_erase
  have hQ'_ne_Qh : Q' ≠ Q_h := Finset.ne_of_mem_erase hQ'_erase
  have nu : ∀ {z u : V}, z ∉ U → u ∈ U → z ≠ u := fun hz hu e => hz (e ▸ hu)
  have un : ∀ {u z : V}, u ∈ U → z ∉ U → u ≠ z := fun hu hz e => hz (e.symm ▸ hu)
  have hremB : 2 ≤ (B Q_h \ {v2, v3}).card := by
    have hsub_sd : B Q_h ⊆ {v2, v3} ∪ (B Q_h \ {v2, v3}) := by
      intro z hz
      by_cases h : z ∈ ({v2, v3} : Finset V)
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hz, h⟩)
    have h1 := Finset.card_le_card hsub_sd
    have h2 := Finset.card_union_le ({v2, v3} : Finset V) (B Q_h \ {v2, v3})
    have h3 : ({v2, v3} : Finset V).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨w, hwinj, hwmem⟩ := emb_of_card (B Q_h \ {v2, v3}) 2 hremB
  have hwB : ∀ j : Fin 2, w j ∈ B Q_h := fun j => (Finset.mem_sdiff.mp (hwmem j)).1
  have hwne : ∀ j : Fin 2, w j ≠ v2 ∧ w j ≠ v3 := by
    intro j
    have hnot := (Finset.mem_sdiff.mp (hwmem j)).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact hnot
  let mh := mStar Q_h hQh_heavy
  let m' := m2 v2 hv2
  obtain ⟨ah, ch, rh, _, hmha, hmhc, hmhr, hahc, hahr, hchr, hsteph⟩ := p4_three_nb mh
  obtain ⟨a', c', r', hr'_def, hm'a, hm'c, hm'r, ha'c, ha'r, hc'r, hstep'⟩ := p4_three_nb m'
  obtain ⟨hQh_inj, qh01, qh12, qh23⟩ := hpath Q_h hQhP
  obtain ⟨hQ'_inj, q'01, q'12, q'23⟩ := hpath Q' hQ'P
  have adj_mh := p4_step_adj adj hsym Q_h qh01 qh12 qh23 mh ah hsteph
  have adj_m' := p4_step_adj adj hsym Q' q'01 q'12 q'23 m' a' hstep'
  have iQh : ∀ {l l' : Fin 4}, l ≠ l' → Q_h l ≠ Q_h l' := fun h e => h (hQh_inj e)
  have iQ' : ∀ {l l' : Fin 4}, l ≠ l' → Q' l ≠ Q' l' := fun h e => h (hQ'_inj e)
  have hQh_Q' : ∀ l l' : Fin 4, Q_h l ≠ Q' l' :=
    fun l l' e => hQ'_ne_Qh.symm (hdisj Q_h hQhP Q' hQ'P l l' e)
  have hQhU : ∀ l, Q_h l ∈ U := fun l => (hUdef _).mpr ⟨Q_h, hQhP, l, rfl⟩
  have hQ'U : ∀ l, Q' l ∈ U := fun l => (hUdef _).mpr ⟨Q', hQ'P, l, rfl⟩
  have hv2N := (Finset.mem_filter.mp (hNheavy_info v2 hv2).2).1
  have hv3N := (Finset.mem_filter.mp hv3B).1
  have hv2XU : v2 ∈ X ∧ v2 ∉ U := ⟨((hN01 _).mp hv2N).1, ((hN01 _).mp hv2N).2.1⟩
  have hv3XU : v3 ∈ X ∧ v3 ∉ U := ⟨((hN01 _).mp hv3N).1, ((hN01 _).mp hv3N).2.1⟩
  have hwXU : ∀ j : Fin 2, w j ∈ X ∧ w j ∉ U := by
    intro j
    have hN := (Finset.mem_filter.mp (hwB j)).1
    exact ⟨((hN01 _).mp hN).1, ((hN01 _).mp hN).2.1⟩
  have hr'_ne_m2v3 : r' ≠ m2 v3 hv3 := by
    rw [hr'_def]
    by_cases hlt : (m2 v2 hv2).val < 2
    · have hlt3 : (m2 v3 hv3).val < 2 := by
        have hb : decide ((m2 v2 hv2).val < 2) = true := decide_eq_true hlt
        rw [hbit_eq] at hb
        exact of_decide_eq_true hb
      rw [if_pos hlt]
      intro e
      rw [← e] at hlt3
      simp at hlt3
    · have hlt3 : ¬ (m2 v3 hv3).val < 2 := by
        have hb : decide ((m2 v2 hv2).val < 2) = false := decide_eq_false hlt
        rw [hbit_eq] at hb
        exact of_decide_eq_false hb
      rw [if_neg hlt]
      intro e
      rw [← e] at hlt3
      simp at hlt3
  -- Edges of the 3 new paths
  have e_w0_ah : adj (Q_h ah) (w 0) :=
    hsym _ _ (hnb _ (hwXU 0).1 _ ((hmStar Q_h hQh_heavy (w 0) (hwB 0)).2.1 ah hmha.symm))
  have e_w0_ch : adj (w 0) (Q_h ch) :=
    hnb _ (hwXU 0).1 _ ((hmStar Q_h hQh_heavy (w 0) (hwB 0)).2.1 ch hmhc.symm)
  have e_v2_a' : adj (Q' a') v2 :=
    hsym _ _ (hnb _ hv2XU.1 _ (hm2_nb v2 hv2 a' hm'a.symm))
  have e_v2_c' : adj v2 (Q' c') :=
    hnb _ hv2XU.1 _ (hm2_nb v2 hv2 c' hm'c.symm)
  have e_v3_r' : adj (Q' r') v3 := by
    have hnb3 := hm2_nb v3 hv3 r' hr'_ne_m2v3
    rw [← hQ2_eq] at hnb3
    exact hsym _ _ (hnb _ hv3XU.1 _ hnb3)
  have e_v3_rh : adj v3 (Q_h rh) :=
    hnb _ hv3XU.1 _ ((hmStar Q_h hQh_heavy v3 hv3B).2.1 rh hmhr.symm)
  have e_w1_rh : adj (Q_h rh) (w 1) :=
    hsym _ _ (hnb _ (hwXU 1).1 _ ((hmStar Q_h hQh_heavy (w 1) (hwB 1)).2.1 rh hmhr.symm))
  -- Insert R1, R2, R3 into P0 := (P.erase Q_h).erase Q'
  let P0 := (P.erase Q_h).erase Q'
  have hP0_sub : ∀ Q0 ∈ P0, Q0 ∈ P ∧ Q0 ≠ Q_h ∧ Q0 ≠ Q' := by
    intro Q0 hQ0
    have h1 := Finset.mem_of_mem_erase hQ0
    exact ⟨Finset.mem_of_mem_erase h1, Finset.ne_of_mem_erase h1, Finset.ne_of_mem_erase hQ0⟩
  have hpath0 : ∀ Q0 ∈ P0, Function.Injective Q0 ∧ adj (Q0 0) (Q0 1) ∧
      adj (Q0 1) (Q0 2) ∧ adj (Q0 2) (Q0 3) :=
    fun Q0 h => hpath Q0 (hP0_sub Q0 h).1
  have hdisj0 : ∀ Q1' ∈ P0, ∀ Q2' ∈ P0, ∀ l l' : Fin 4, Q1' l = Q2' l' → Q1' = Q2' :=
    fun Q1' h1 Q2' h2 => hdisj Q1' (hP0_sub Q1' h1).1 Q2' (hP0_sub Q2' h2).1
  have oQh : ∀ l, ∀ Q0 ∈ P0, ∀ l', Q_h l ≠ Q0 l' := fun l Q0 h l' e =>
    (hP0_sub Q0 h).2.1 (hdisj Q_h hQhP Q0 (hP0_sub Q0 h).1 l l' e).symm
  have oQ' : ∀ l, ∀ Q0 ∈ P0, ∀ l', Q' l ≠ Q0 l' := fun l Q0 h l' e =>
    (hP0_sub Q0 h).2.2 (hdisj Q' hQ'P Q0 (hP0_sub Q0 h).1 l l' e).symm
  have oOut : ∀ z, z ∉ U → ∀ Q0 ∈ P0, ∀ l', z ≠ Q0 l' := fun z hz Q0 h l' e =>
    hz ((hUdef _).mpr ⟨Q0, (hP0_sub Q0 h).1, l', e.symm⟩)
  obtain ⟨⟨p1, d1⟩, n1⟩ := insert_good adj P0 ![Q_h mh, Q_h ah, w 0, Q_h ch]
    hpath0 hdisj0
    ⟨inj4 (iQh hmha) (un (hQhU mh) (hwXU 0).2) (iQh hmhc)
      (un (hQhU ah) (hwXU 0).2) (iQh hahc) (nu (hwXU 0).2 (hQhU ch)),
      adj_mh, e_w0_ah, e_w0_ch⟩
    (fin4_cases _ (oQh mh) (oQh ah) (oOut (w 0) (hwXU 0).2) (oQh ch))
  obtain ⟨⟨p2, d2⟩, n2⟩ := insert_good adj
    (insert ![Q_h mh, Q_h ah, w 0, Q_h ch] P0) ![Q' m', Q' a', v2, Q' c'] p1 d1
    ⟨inj4 (iQ' hm'a) (un (hQ'U m') hv2XU.2) (iQ' hm'c)
      (un (hQ'U a') hv2XU.2) (iQ' ha'c) (nu hv2XU.2 (hQ'U c')),
      adj_m', e_v2_a', e_v2_c'⟩
    (by
      intro l Q0 hQ0
      rcases Finset.mem_insert.mp hQ0 with h | h
      · rw [h]
        revert l
        refine fin4_cases _ ?_ ?_ ?_ ?_
        · exact fin4_cases _ (hQh_Q' mh m').symm (hQh_Q' ah m').symm
            (un (hQ'U m') (hwXU 0).2) (hQh_Q' ch m').symm
        · exact fin4_cases _ (hQh_Q' mh a').symm (hQh_Q' ah a').symm
            (un (hQ'U a') (hwXU 0).2) (hQh_Q' ch a').symm
        · exact fin4_cases _ (nu hv2XU.2 (hQhU mh))
            (nu hv2XU.2 (hQhU ah)) (hwne 0).1.symm
            (nu hv2XU.2 (hQhU ch))
        · exact fin4_cases _ (hQh_Q' mh c').symm (hQh_Q' ah c').symm
            (un (hQ'U c') (hwXU 0).2) (hQh_Q' ch c').symm
      · revert l
        exact fin4_cases _ (oQ' m' Q0 h) (oQ' a' Q0 h)
          (oOut v2 hv2XU.2 Q0 h) (oQ' c' Q0 h))
  obtain ⟨⟨p3, d3⟩, n3⟩ := insert_good adj
    (insert ![Q' m', Q' a', v2, Q' c'] (insert ![Q_h mh, Q_h ah, w 0, Q_h ch] P0))
    ![Q' r', v3, Q_h rh, w 1] p2 d2
    ⟨inj4 (un (hQ'U r') hv3XU.2) (hQh_Q' rh r').symm
      (un (hQ'U r') (hwXU 1).2) (nu hv3XU.2 (hQhU rh))
      (hwne 1).2.symm (un (hQhU rh) (hwXU 1).2),
      e_v3_r', e_v3_rh, e_w1_rh⟩
    (by
      intro l Q0 hQ0
      rcases Finset.mem_insert.mp hQ0 with h | h
      · rw [h]
        revert l
        refine fin4_cases _ ?_ ?_ ?_ ?_
        · exact fin4_cases _ (iQ' hm'r.symm) (iQ' ha'r.symm)
            (un (hQ'U r') hv2XU.2) (iQ' hc'r.symm)
        · exact fin4_cases _ (nu hv3XU.2 (hQ'U m'))
            (nu hv3XU.2 (hQ'U a')) hv23.symm
            (nu hv3XU.2 (hQ'U c'))
        · exact fin4_cases _ (hQh_Q' rh m') (hQh_Q' rh a')
            (un (hQhU rh) hv2XU.2) (hQh_Q' rh c')
        · exact fin4_cases _ (nu (hwXU 1).2 (hQ'U m'))
            (nu (hwXU 1).2 (hQ'U a')) (hwne 1).1
            (nu (hwXU 1).2 (hQ'U c'))
      · rcases Finset.mem_insert.mp h with h | h
        · rw [h]
          revert l
          refine fin4_cases _ ?_ ?_ ?_ ?_
          · exact fin4_cases _ (hQh_Q' mh r').symm (hQh_Q' ah r').symm
              (un (hQ'U r') (hwXU 0).2) (hQh_Q' ch r').symm
          · exact fin4_cases _ (nu hv3XU.2 (hQhU mh))
              (nu hv3XU.2 (hQhU ah)) (hwne 0).2.symm
              (nu hv3XU.2 (hQhU ch))
          · exact fin4_cases _ (iQh hmhr.symm) (iQh hahr.symm)
              (un (hQhU rh) (hwXU 0).2) (iQh hchr.symm)
          · exact fin4_cases _ (nu (hwXU 1).2 (hQhU mh))
              (nu (hwXU 1).2 (hQhU ah))
              (fun e => absurd (hwinj e.symm) (by decide))
              (nu (hwXU 1).2 (hQhU ch))
        · revert l
          exact fin4_cases _ (oQ' r' Q0 h) (oOut v3 hv3XU.2 Q0 h)
            (oQh rh Q0 h) (oOut (w 1) (hwXU 1).2 Q0 h))
  have hle := hPmax _ ⟨p3, d3⟩
  rw [Finset.card_insert_of_notMem n3, Finset.card_insert_of_notMem n2,
    Finset.card_insert_of_notMem n1] at hle
  have hP0_card : P0.card = P.card - 2 := by
    dsimp [P0]
    rw [Finset.card_erase_of_mem hQ'_erase, Finset.card_erase_of_mem hQhP]
    omega
  have hP2 : 2 ≤ P.card := by
    have h1 : 1 ≤ (P.erase Q_h).card := Finset.card_pos.mpr ⟨Q', hQ'_erase⟩
    rw [Finset.card_erase_of_mem hQhP] at h1
    omega
  omega

theorem endpoints_ne {k t : ℕ} (e : ForestEdge k t) : (endpoints e).1 ≠ (endpoints e).2 := by
  rcases e with ⟨i, j⟩ | i
  · intro h
    have h1 : (Sum.inl (i, j.castSucc) : ForestVertex k t) = Sum.inl (i, j.succ) := h
    have h2 : j.castSucc = j.succ := (Prod.mk.inj (Sum.inl.inj h1)).2
    have h3 := congrArg Fin.val h2
    simp at h3
  · intro h
    have h1 : (Sum.inr (i, 0) : ForestVertex k t) = Sum.inr (i, 1) := h
    have h2 : (0 : Fin 2) = 1 := (Prod.mk.inj (Sum.inr.inj h1)).2
    exact absurd h2 (by decide)

theorem edge_inj {k t : ℕ} (e e' : ForestEdge k t)
    (h : ((endpoints e).1 = (endpoints e').1 ∧ (endpoints e).2 = (endpoints e').2) ∨
      ((endpoints e).1 = (endpoints e').2 ∧ (endpoints e).2 = (endpoints e').1)) : e = e' := by
  rcases e with ⟨i, j⟩ | i <;> rcases e' with ⟨i', j'⟩ | i'
  · rcases h with ⟨h1, -⟩ | ⟨h1, h2⟩
    · have h3 : (Sum.inl (i, j.castSucc) : ForestVertex k t) = Sum.inl (i', j'.castSucc) := h1
      have h4 := Prod.mk.inj (Sum.inl.inj h3)
      have h5 := Fin.castSucc_injective _ h4.2
      rw [h4.1, h5]
    · exfalso
      have h3 : (Sum.inl (i, j.castSucc) : ForestVertex k t) = Sum.inl (i', j'.succ) := h1
      have h4 : (Sum.inl (i, j.succ) : ForestVertex k t) = Sum.inl (i', j'.castSucc) := h2
      have h5 := congrArg Fin.val (Prod.mk.inj (Sum.inl.inj h3)).2
      have h6 := congrArg Fin.val (Prod.mk.inj (Sum.inl.inj h4)).2
      simp at h5 h6
      omega
  · exfalso
    rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
    · have h3 : (Sum.inl (i, j.castSucc) : ForestVertex k t) = Sum.inr (i', 0) := h1
      exact absurd h3 Sum.inl_ne_inr
    · have h3 : (Sum.inl (i, j.castSucc) : ForestVertex k t) = Sum.inr (i', 1) := h1
      exact absurd h3 Sum.inl_ne_inr
  · exfalso
    rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
    · have h3 : (Sum.inr (i, 0) : ForestVertex k t) = Sum.inl (i', j'.castSucc) := h1
      exact absurd h3 Sum.inr_ne_inl
    · have h3 : (Sum.inr (i, 0) : ForestVertex k t) = Sum.inl (i', j'.succ) := h1
      exact absurd h3 Sum.inr_ne_inl
  · rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
    · have h3 : (Sum.inr (i, 0) : ForestVertex k t) = Sum.inr (i', 0) := h1
      rw [(Prod.mk.inj (Sum.inr.inj h3)).1]
    · exfalso
      have h3 : (Sum.inr (i, 0) : ForestVertex k t) = Sum.inr (i', 1) := h1
      exact absurd (Prod.mk.inj (Sum.inr.inj h3)).2 (by decide)

theorem partner_map (k t : ℕ) : ∃ τ : ForestVertex k t → ForestVertex k t,
    (∀ p, τ (τ p) = p) ∧
    (∀ p, ∃ e : ForestEdge k t, Retained Finset.univ e ∧
      ((p = (endpoints e).1 ∧ τ p = (endpoints e).2) ∨
        (p = (endpoints e).2 ∧ τ p = (endpoints e).1))) ∧
    (∀ e : ForestEdge k t, Retained Finset.univ e →
      τ (endpoints e).1 = (endpoints e).2 ∧ τ (endpoints e).2 = (endpoints e).1) := by
  refine ⟨Sum.elim (fun p => Sum.inl (p.1, ![1, 0, 3, 2] p.2))
    (fun p => Sum.inr (p.1, ![1, 0] p.2)), ?_, ?_, ?_⟩
  · rintro (⟨i, j⟩ | ⟨i, b⟩)
    · fin_cases j <;> rfl
    · fin_cases b <;> rfl
  · rintro (⟨i, j⟩ | ⟨i, b⟩)
    · fin_cases j
      · exact ⟨Sum.inl (i, 0), Or.inl (by decide), Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨Sum.inl (i, 0), Or.inl (by decide), Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨Sum.inl (i, 2), Or.inl (by decide), Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨Sum.inl (i, 2), Or.inl (by decide), Or.inr ⟨rfl, rfl⟩⟩
    · fin_cases b
      · exact ⟨Sum.inr i, trivial, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨Sum.inr i, trivial, Or.inr ⟨rfl, rfl⟩⟩
  · rintro (⟨i, j⟩ | i) hr
    · fin_cases j
      · exact ⟨rfl, rfl⟩
      · exfalso
        rcases hr with h | h
        · exact h rfl
        · exact h (Finset.mem_univ i)
      · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩

theorem retained_family (k t : ℕ) : ∃ ι : (Fin k × Fin 2) ⊕ Fin t → ForestEdge k t,
    Function.Injective ι ∧ ∀ m, Retained Finset.univ (ι m) := by
  refine ⟨Sum.elim (fun p => Sum.inl (p.1, ![0, 2] p.2)) Sum.inr, ?_, ?_⟩
  · rintro (⟨i, b⟩ | i) (⟨i', b'⟩ | i') h
    · have h1 : (Sum.inl (i, ![0, 2] b) : ForestEdge k t) = Sum.inl (i', ![0, 2] b') := h
      obtain ⟨h3, h4⟩ := Prod.mk.inj (Sum.inl.inj h1)
      subst h3
      fin_cases b <;> fin_cases b' <;> first | rfl | exact absurd h4 (by decide)
    · have h1 : (Sum.inl (i, ![0, 2] b) : ForestEdge k t) = Sum.inr i' := h
      exact absurd h1 Sum.inl_ne_inr
    · have h1 : (Sum.inr i : ForestEdge k t) = Sum.inl (i', ![0, 2] b') := h
      exact absurd h1 Sum.inr_ne_inl
    · have h1 : (Sum.inr i : ForestEdge k t) = Sum.inr i' := h
      rw [Sum.inr.inj h1]
  · rintro (⟨i, b⟩ | i)
    · show ![(0 : Fin 3), 2] b ≠ 1 ∨ i ∉ (Finset.univ : Finset (Fin k))
      left
      fin_cases b <;> decide
    · exact trivial

theorem deletion_step_le (n k t : ℕ) (hk : 2 ≤ k) (ht : 1 ≤ t) (hn : 22*k+2*t ≤ n)
    (c : Coloring n) (f : ForestVertex k t ↪ Fin n)
    (hf : ∀ e e' : ForestEdge k t, Retained Finset.univ e → Retained Finset.univ e' → e ≠ e' →
      c s(f (endpoints e).1, f (endpoints e).2) ≠
        c s(f (endpoints e').1, f (endpoints e').2))
    (hfree : ¬ HasRainbow (t:=t) c (∅ : Finset (Fin k))) :
    ∃ v : Fin n, (∀ p : ForestVertex k t, f p ≠ v) ∧
      Nat.card {a : Fin (n.choose 2 + 1) //
        (∃ u : Fin n, u ≠ v ∧ c s(v, u) = a) ∧
          ∀ x y : Fin n, x ≠ y → c s(x, y) = a → x = v ∨ y = v} ≤ 2*k+t-2 := by
  classical
  by_contra hcon
  push Not at hcon
  have hch : ∀ (v : Fin n) (a : Fin (n.choose 2 + 1)), ∃ u : Fin n,
      (∃ u' : Fin n, u' ≠ v ∧ c s(v, u') = a) → (u ≠ v ∧ c s(v, u) = a) := by
    intro v a
    by_cases h : ∃ u' : Fin n, u' ≠ v ∧ c s(v, u') = a
    · obtain ⟨u, hu⟩ := h
      exact ⟨u, fun _ => hu⟩
    · exact ⟨v, fun h' => absurd h' h⟩
  choose w hw using hch
  obtain ⟨X, hX⟩ : ∃ X : Finset (Fin n), ∀ v, v ∈ X ↔ ∀ p : ForestVertex k t, f p ≠ v :=
    ⟨Finset.univ.filter (fun v => ∀ p : ForestVertex k t, f p ≠ v), fun v => by simp⟩
  obtain ⟨priv, hpriv⟩ : ∃ priv : Fin n → Finset (Fin (n.choose 2 + 1)), ∀ v a, a ∈ priv v ↔
      ((∃ u : Fin n, u ≠ v ∧ c s(v, u) = a) ∧
        ∀ x y : Fin n, x ≠ y → c s(x, y) = a → x = v ∨ y = v) :=
    ⟨fun v => Finset.univ.filter (fun a => (∃ u : Fin n, u ≠ v ∧ c s(v, u) = a) ∧
      ∀ x y : Fin n, x ≠ y → c s(x, y) = a → x = v ∨ y = v), fun v a => by simp⟩
  have hprivcard : ∀ v, v ∈ X → 2*k+t-1 ≤ (priv v).card := by
    intro v hv
    have h1 := hcon v ((hX v).mp hv)
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
    have h3 := lt_of_lt_of_le h1 (Finset.card_le_card
      (fun a ha => (hpriv v a).mpr (Finset.mem_filter.mp ha).2))
    omega
  have hwp : ∀ v a, a ∈ priv v → w v a ≠ v ∧ c s(v, w v a) = a :=
    fun v a ha => hw v a ((hpriv v a).mp ha).1
  obtain ⟨nb, hnbdef, hnbcard⟩ : ∃ nb : Fin n → Finset (Fin n),
      (∀ v u, u ∈ nb v ↔ ∃ a ∈ priv v, w v a = u) ∧ ∀ v, (nb v).card = (priv v).card := by
    refine ⟨fun v => (priv v).image (w v), fun v u => by simp, fun v => ?_⟩
    show ((priv v).image (w v)).card = (priv v).card
    apply Finset.card_image_of_injOn
    intro a ha a' ha' e
    have h1 := (hwp v a (Finset.mem_coe.mp ha)).2
    have h2 := (hwp v a' (Finset.mem_coe.mp ha')).2
    have e' : w v a = w v a' := e
    calc a = c s(v, w v a) := h1.symm
      _ = c s(v, w v a') := by rw [e']
      _ = a' := h2
  obtain ⟨GE, hGE⟩ : ∃ GE : Sym2 (Fin n) → Prop, ∀ z, GE z ↔
      ((∃ e : ForestEdge k t, Retained Finset.univ e ∧
          z = s(f (endpoints e).1, f (endpoints e).2)) ∨
        (∃ x ∈ X, ∃ a ∈ priv x, z = s(x, w x a))) := ⟨_, fun _ => Iff.rfl⟩
  have rainbow : ∀ z z', GE z → GE z' → c z = c z' → z = z' := by
    intro z z' hz hz' hc
    rcases (hGE z).mp hz with ⟨e, he, rfl⟩ | ⟨x, hx, a, ha, rfl⟩ <;>
      rcases (hGE z').mp hz' with ⟨e', he', rfl⟩ | ⟨x', hx', a', ha', rfl⟩
    · by_contra hne
      have hee : e ≠ e' := fun h => hne (by rw [h])
      exact hf e e' he he' hee hc
    · exfalso
      have h1 := (hwp x' a' ha').2
      have h2 := ((hpriv x' a').mp ha').2 (f (endpoints e).1) (f (endpoints e).2)
        (fun h => endpoints_ne e (f.injective h)) (hc.trans h1)
      rcases h2 with h2 | h2
      · exact (hX x').mp hx' _ h2
      · exact (hX x').mp hx' _ h2
    · exfalso
      have h1 := (hwp x a ha).2
      have h2 := ((hpriv x a).mp ha).2 (f (endpoints e').1) (f (endpoints e').2)
        (fun h => endpoints_ne e' (f.injective h)) (hc.symm.trans h1)
      rcases h2 with h2 | h2
      · exact (hX x).mp hx _ h2
      · exact (hX x).mp hx _ h2
    · have h1 := hwp x a ha
      have h1' := hwp x' a' ha'
      have haa : a = a' := h1.2.symm.trans (hc.trans h1'.2)
      by_cases hxx : x = x'
      · subst hxx
        subst haa
        rfl
      · have p1 := ((hpriv x a).mp ha).2 x' (w x' a') (Ne.symm h1'.1) (h1'.2.trans haa.symm)
        have p2 := ((hpriv x' a').mp ha').2 x (w x a) (Ne.symm h1.1) (h1.2.trans haa)
        have q1 : w x' a' = x := by
          rcases p1 with h | h
          · exact absurd h.symm hxx
          · exact h
        have q2 : w x a = x' := by
          rcases p2 with h | h
          · exact absurd h hxx
          · exact h
        rw [q1, q2]
        exact Sym2.eq_swap
  obtain ⟨adj, hadj⟩ : ∃ adj : Fin n → Fin n → Prop,
      ∀ u v, adj u v ↔ (u ≠ v ∧ GE s(u, v)) := ⟨_, fun _ _ => Iff.rfl⟩
  have hsym : ∀ u v, adj u v → adj v u := by
    intro u v h
    obtain ⟨h1, h2⟩ := (hadj u v).mp h
    refine (hadj v u).mpr ⟨h1.symm, ?_⟩
    rw [Sym2.eq_swap]
    exact h2
  have hirr : ∀ u, ¬ adj u u := fun u h => ((hadj u u).mp h).1 rfl
  obtain ⟨τ, hττ, hτe, hτr⟩ := partner_map k t
  choose e0 he0 using hτe
  have hτne : ∀ p, τ p ≠ p := by
    intro p h
    rcases (he0 p).2 with h1 | h1
    · exact endpoints_ne (e0 p) (h1.1.symm.trans (h.symm.trans h1.2))
    · exact endpoints_ne (e0 p) (h1.2.symm.trans (h.trans h1.1))
  have he0p : ∀ p, (p = (endpoints (e0 p)).1 ∨ p = (endpoints (e0 p)).2) :=
    fun p => (he0 p).2.imp (fun h => h.1) (fun h => h.1)
  have he0τ : ∀ p, (τ p = (endpoints (e0 p)).1 ∨ τ p = (endpoints (e0 p)).2) :=
    fun p => (he0 p).2.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
  obtain ⟨σ, hσf, hσX⟩ : ∃ σ : Fin n → Fin n,
      (∀ p, σ (f p) = f (τ p)) ∧ ∀ v, v ∈ X → σ v = v := by
    refine ⟨fun v => if h : ∃ p, f p = v then f (τ h.choose) else v,
      fun p => ?_, fun v hv => ?_⟩
    · have h : ∃ q, f q = f p := ⟨p, rfl⟩
      have hc : h.choose = p := f.injective h.choose_spec
      show (if h : ∃ q, f q = f p then f (τ h.choose) else f p) = f (τ p)
      rw [dif_pos h, hc]
    · have h : ¬ ∃ p, f p = v := fun ⟨p, hp⟩ => (hX v).mp hv p hp
      show (if h : ∃ p, f p = v then f (τ h.choose) else v) = v
      rw [dif_neg h]
  obtain ⟨eo, heo⟩ : ∃ eo : Fin n → ForestEdge k t, ∀ p, eo (f p) = e0 p := by
    refine ⟨fun v => if h : ∃ p, f p = v then e0 h.choose else e0 (Sum.inl (⟨0, by omega⟩, 0)),
      fun p => ?_⟩
    have h : ∃ q, f q = f p := ⟨p, rfl⟩
    have hc : h.choose = p := f.injective h.choose_spec
    show (if h : ∃ q, f q = f p then e0 h.choose else e0 (Sum.inl (⟨0, by omega⟩, 0))) = e0 p
    rw [dif_pos h, hc]
  have hW : ∀ v, v ∉ X → ∃ p, f p = v := by
    intro v hv
    by_contra h
    exact hv ((hX v).mpr (fun p hp => h ⟨p, hp⟩))
  have hfX : ∀ p, f p ∉ X := fun p h => (hX _).mp h p rfl
  have hσW : ∀ u, u ∉ X → σ u ∉ X := by
    intro u hu
    obtain ⟨p, rfl⟩ := hW u hu
    rw [hσf]
    exact hfX _
  have hσσ : ∀ u, u ∉ X → σ (σ u) = u := by
    intro u hu
    obtain ⟨p, rfl⟩ := hW u hu
    rw [hσf, hσf, hττ]
  have hMadj : ∀ p, adj (f p) (f (τ p)) := by
    intro p
    refine (hadj _ _).mpr ⟨fun h => hτne p (f.injective h).symm, (hGE _).mpr (Or.inl ?_)⟩
    rcases (he0 p).2 with h1 | h1
    · exact ⟨e0 p, (he0 p).1, by rw [← h1.1, ← h1.2]⟩
    · refine ⟨e0 p, (he0 p).1, ?_⟩
      rw [← h1.1, ← h1.2]
      exact Sym2.eq_swap
  have hσadj : ∀ u, u ∉ X → adj u (σ u) := by
    intro u hu
    obtain ⟨p, rfl⟩ := hW u hu
    rw [hσf]
    exact hMadj p
  have hWW : ∀ u v, adj u v → u ∉ X → v ∉ X → v = σ u := by
    intro u v h hu hv
    obtain ⟨p, rfl⟩ := hW u hu
    obtain ⟨q, rfl⟩ := hW v hv
    rw [hσf]
    obtain ⟨-, hge⟩ := (hadj _ _).mp h
    rcases (hGE _).mp hge with ⟨e, he, heq⟩ | ⟨x, hx, _, -, heq⟩
    · obtain ⟨t1, t2⟩ := hτr e he
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have e1 := f.injective h1
        have e2 := f.injective h2
        rw [e2, e1, t1]
      · have e1 := f.injective h1
        have e2 := f.injective h2
        rw [e2, e1, t2]
    · exfalso
      rcases Sym2.eq_iff.mp heq with ⟨h1, -⟩ | ⟨-, h2⟩
      · apply hfX p
        rw [h1]
        exact hx
      · apply hfX q
        rw [h2]
        exact hx
  have hnbadj : ∀ x, x ∈ X → ∀ u, u ∈ nb x → adj x u := by
    intro x hx u hu
    obtain ⟨a, ha, rfl⟩ := (hnbdef x u).mp hu
    exact (hadj _ _).mpr ⟨(hwp x a ha).1.symm, (hGE _).mpr (Or.inr ⟨x, hx, a, ha, rfl⟩)⟩
  have hdeg : ∀ x, x ∈ X → 2*k+t-1 ≤ (nb x).card := by
    intro x hx
    rw [hnbcard]
    exact hprivcard x hx
  have hXcard : 18 * k ≤ X.card := by
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ X ∪ Finset.univ.image f := by
      intro v _
      by_cases hv : v ∈ X
      · exact Finset.mem_union_left _ hv
      · obtain ⟨p, rfl⟩ := hW v hv
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le X (Finset.univ.image f)
    have h3 : (Finset.univ.image f).card ≤ Fintype.card (ForestVertex k t) :=
      Finset.card_image_le
    have h4 : Fintype.card (ForestVertex k t) = k*4 + t*2 := by simp
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  obtain ⟨P, hPcard, hPpath, hPdisj⟩ := packing_core_low_deg adj hsym hirr X σ hσW hσσ hσadj k
    (2*k+t-1) hk (by omega) nb hnbadj hdeg hXcard
  obtain ⟨pth, hpinj, hpmem⟩ := emb_of_card P k hPcard
  have hjoint : ∀ i i' l l', pth i l = pth i' l' → i = i' ∧ l = l' := by
    intro i i' l l' h
    have h1 := hpinj (hPdisj _ (hpmem i) _ (hpmem i') l l' h)
    subst h1
    exact ⟨rfl, (hPpath _ (hpmem i)).1 h⟩
  have hcover : ∀ i, ∃ u1 u2 : Fin n, ∀ l, pth i l ∉ X →
      (pth i l = u1 ∨ pth i l = σ u1 ∨ pth i l = u2 ∨ pth i l = σ u2) := by
    intro i
    obtain ⟨hinj, a01, a12, a23⟩ := hPpath _ (hpmem i)
    exact touch_two adj X σ hWW hsym (pth i) hinj a01 a12 a23
  choose u1 u2 hu using hcover
  have share : ∀ e e' : ForestEdge k t, Retained Finset.univ e → Retained Finset.univ e' →
      ∀ a, (a = (endpoints e).1 ∨ a = (endpoints e).2) →
        (a = (endpoints e').1 ∨ a = (endpoints e').2) → e = e' := by
    intro e e' he he' a h h'
    obtain ⟨t1, t2⟩ := hτr e he
    obtain ⟨t1', t2'⟩ := hτr e' he'
    apply edge_inj
    rcases h with h | h <;> rcases h' with h' | h'
    · exact Or.inl ⟨h.symm.trans h', by rw [← t1, ← t1', ← h, ← h']⟩
    · exact Or.inr ⟨h.symm.trans h', by rw [← t1, ← t2', ← h, ← h']⟩
    · exact Or.inr ⟨by rw [← t2, ← t1', ← h, ← h'], h.symm.trans h'⟩
    · exact Or.inl ⟨by rw [← t2, ← t2', ← h, ← h'], h.symm.trans h'⟩
  have htouch : ∀ e : ForestEdge k t, Retained Finset.univ e → ∀ a : ForestVertex k t,
      (a = (endpoints e).1 ∨ a = (endpoints e).2) → ∀ i l, pth i l = f a →
      (e = eo (u1 i) ∨ e = eo (u2 i)) := by
    intro e he a ha i l hl
    have key : ∀ u : Fin n, (f a = u ∨ f a = σ u) → e = eo u := by
      intro u hu'
      rcases hu' with h | h
      · rw [← h, heo]
        exact share e (e0 a) he (he0 a).1 a ha (he0p a)
      · by_cases hux : u ∈ X
        · exfalso
          rw [hσX u hux] at h
          apply hfX a
          rw [h]
          exact hux
        · obtain ⟨q, rfl⟩ := hW u hux
          rw [hσf] at h
          have haq : a = τ q := f.injective h
          rw [heo]
          refine share e (e0 q) he (he0 q).1 a ha ?_
          rw [haq]
          exact he0τ q
    have hc := hu i l (by rw [hl]; exact hfX a)
    rw [hl] at hc
    rcases hc with h | h | h | h
    · exact Or.inl (key _ (Or.inl h))
    · exact Or.inl (key _ (Or.inr h))
    · exact Or.inr (key _ (Or.inl h))
    · exact Or.inr (key _ (Or.inr h))
  obtain ⟨T, hTcard, hTmem⟩ : ∃ T : Finset (ForestEdge k t),
      T.card ≤ 2 * k ∧ ∀ i, eo (u1 i) ∈ T ∧ eo (u2 i) ∈ T := by
    refine ⟨Finset.univ.image (fun i => eo (u1 i)) ∪ Finset.univ.image (fun i => eo (u2 i)),
      ?_, fun i => ⟨?_, ?_⟩⟩
    · have h1 := Finset.card_union_le (Finset.univ.image (fun i => eo (u1 i)))
        (Finset.univ.image (fun i => eo (u2 i)))
      have h2 : (Finset.univ.image (fun i => eo (u1 i))).card ≤ k := by
        calc (Finset.univ.image (fun i => eo (u1 i))).card
            ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
          _ = k := by simp
      have h3 : (Finset.univ.image (fun i => eo (u2 i))).card ≤ k := by
        calc (Finset.univ.image (fun i => eo (u2 i))).card
            ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
          _ = k := by simp
      omega
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  obtain ⟨ι, hιinj, hιret⟩ := retained_family k t
  obtain ⟨A, hA⟩ : ∃ A : Finset ((Fin k × Fin 2) ⊕ Fin t), ∀ m, m ∈ A ↔ ι m ∉ T :=
    ⟨Finset.univ.filter (fun m => ι m ∉ T), fun m => by simp⟩
  obtain ⟨A', hA'⟩ : ∃ A' : Finset ((Fin k × Fin 2) ⊕ Fin t), ∀ m, m ∈ A' ↔ ι m ∈ T :=
    ⟨Finset.univ.filter (fun m => ι m ∈ T), fun m => by simp⟩
  have hAcard : t ≤ A.card := by
    have h1 : A'.card ≤ T.card := by
      rw [← Finset.card_image_of_injective A' hιinj]
      apply Finset.card_le_card
      intro e he
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp he
      exact (hA' m).mp hm
    have h2 : (Finset.univ : Finset ((Fin k × Fin 2) ⊕ Fin t)) ⊆ A ∪ A' := by
      intro m _
      by_cases hm : ι m ∈ T
      · exact Finset.mem_union_right _ ((hA' m).mpr hm)
      · exact Finset.mem_union_left _ ((hA m).mpr hm)
    have h3 := Finset.card_le_card h2
    have h4 := Finset.card_union_le A A'
    have h5 : (Finset.univ : Finset ((Fin k × Fin 2) ⊕ Fin t)).card = k * 2 + t := by simp
    omega
  obtain ⟨y, hyinj, hyA⟩ := emb_of_card A t hAcard
  have hyT : ∀ i, ι (y i) ∉ T := fun i => (hA _).mp (hyA i)
  obtain ⟨g, hgl, hg0, hg1⟩ : ∃ g : ForestVertex k t → Fin n,
      (∀ i l, g (Sum.inl (i, l)) = pth i l) ∧
      (∀ i, g (Sum.inr (i, 0)) = f (endpoints (ι (y i))).1) ∧
      (∀ i, g (Sum.inr (i, 1)) = f (endpoints (ι (y i))).2) :=
    ⟨Sum.elim (fun p => pth p.1 p.2)
      (fun p => ![f (endpoints (ι (y p.1))).1, f (endpoints (ι (y p.1))).2] p.2),
      fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have gend : ∀ i (b : Fin 2), ∃ a, (a = (endpoints (ι (y i))).1 ∨
      a = (endpoints (ι (y i))).2) ∧ g (Sum.inr (i, b)) = f a := by
    intro i b
    fin_cases b
    · exact ⟨_, Or.inl rfl, hg0 i⟩
    · exact ⟨_, Or.inr rfl, hg1 i⟩
  have hmiss : ∀ i l i' (b : Fin 2), pth i l ≠ g (Sum.inr (i', b)) := by
    intro i l i' b h
    obtain ⟨a, ha, hga⟩ := gend i' b
    rcases htouch _ (hιret _) a ha i l (h.trans hga) with h' | h'
    · apply hyT i'
      rw [h']
      exact (hTmem i).1
    · apply hyT i'
      rw [h']
      exact (hTmem i).2
  have hginj : Function.Injective g := by
    rintro (⟨i, l⟩ | ⟨i, b⟩) (⟨i', l'⟩ | ⟨i', b'⟩) h
    · rw [hgl, hgl] at h
      obtain ⟨h1, h2⟩ := hjoint i i' l l' h
      rw [h1, h2]
    · exfalso
      rw [hgl] at h
      exact hmiss i l i' b' h
    · exfalso
      rw [hgl] at h
      exact hmiss i' l' i b h.symm
    · have hii : i = i' := by
        obtain ⟨a, ha, hga⟩ := gend i b
        obtain ⟨a', ha', hga'⟩ := gend i' b'
        have haa : a = a' := f.injective (hga.symm.trans (h.trans hga'))
        subst haa
        exact hyinj (hιinj (share _ _ (hιret _) (hιret _) a ha ha'))
      subst hii
      fin_cases b <;> fin_cases b'
      · rfl
      · exfalso
        have h' : g (Sum.inr (i, 0)) = g (Sum.inr (i, 1)) := h
        rw [hg0, hg1] at h'
        exact endpoints_ne _ (f.injective h')
      · exfalso
        have h' : g (Sum.inr (i, 1)) = g (Sum.inr (i, 0)) := h
        rw [hg0, hg1] at h'
        exact endpoints_ne _ (f.injective h').symm
      · rfl
  have hgedge : ∀ e : ForestEdge k t, GE s(g (endpoints e).1, g (endpoints e).2) := by
    rintro (⟨i, j⟩ | i)
    · obtain ⟨-, a01, a12, a23⟩ := hPpath _ (hpmem i)
      fin_cases j
      · show GE s(g (Sum.inl (i, 0)), g (Sum.inl (i, 1)))
        rw [hgl, hgl]
        exact ((hadj _ _).mp a01).2
      · show GE s(g (Sum.inl (i, 1)), g (Sum.inl (i, 2)))
        rw [hgl, hgl]
        exact ((hadj _ _).mp a12).2
      · show GE s(g (Sum.inl (i, 2)), g (Sum.inl (i, 3)))
        rw [hgl, hgl]
        exact ((hadj _ _).mp a23).2
    · show GE s(g (Sum.inr (i, 0)), g (Sum.inr (i, 1)))
      rw [hg0, hg1]
      exact (hGE _).mpr (Or.inl ⟨ι (y i), hιret _, rfl⟩)
  refine hfree ⟨⟨g, hginj⟩, fun e e' _ _ hne heq => hne (edge_inj e e' ?_)⟩
  have hz := rainbow _ _ (hgedge e) (hgedge e') heq
  rcases Sym2.eq_iff.mp hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hginj h1, hginj h2⟩
  · exact Or.inr ⟨hginj h1, hginj h2⟩

theorem delete_vertex {n k t : ℕ} (c : Coloring (n+1)) (v : Fin (n+1))
    (f : ForestVertex k t ↪ Fin (n+1)) (hfv : ∀ p : ForestVertex k t, f p ≠ v)
    (hf : ∀ e e' : ForestEdge k t, Retained Finset.univ e → Retained Finset.univ e' → e ≠ e' →
        c s(f (endpoints e).1, f (endpoints e).2) ≠
          c s(f (endpoints e').1, f (endpoints e').2))
    (hfree : ¬ HasRainbow (t:=t) c (∅ : Finset (Fin k))) :
    ∃ c' : Coloring n, HasRainbow (t:=t) c' (Finset.univ : Finset (Fin k)) ∧
      ¬ HasRainbow (t:=t) c' (∅ : Finset (Fin k)) ∧
      usedColors c ≤ usedColors c' +
        Nat.card {a : Fin ((n+1).choose 2 + 1) //
          (∃ u : Fin (n+1), u ≠ v ∧ c s(v, u) = a) ∧
            ∀ x y : Fin (n+1), x ≠ y → c s(x, y) = a → x = v ∨ y = v} := by
  classical
  let ι : Fin n → Fin (n+1) := v.succAbove
  have hι : Function.Injective ι := Fin.succAbove_right_injective
  have hsurj : ∀ y : Fin (n+1), y ≠ v → ∃ x, ι x = y := fun y hy => Fin.exists_succAbove_eq hy
  let A : Finset (Fin ((n+1).choose 2 + 1)) :=
    Finset.univ.filter (fun a => ∃ x y : Fin n, x ≠ y ∧ c s(ι x, ι y) = a)
  have memA : ∀ {x y : Fin n}, x ≠ y → c s(ι x, ι y) ∈ A := by
    intro x y hxy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, y, hxy, rfl⟩
  have hA : A.card ≤ n.choose 2 := by
    let F : {e : Sym2 (Fin n) // ¬ e.IsDiag} → Fin ((n+1).choose 2 + 1) :=
      fun e => c (e.1.map ι)
    have hsub : A ⊆ Finset.univ.image F := by
      intro a ha
      obtain ⟨x, y, hxy, rfl⟩ := (Finset.mem_filter.mp ha).2
      refine Finset.mem_image.mpr ⟨⟨s(x, y), ?_⟩, Finset.mem_univ _, ?_⟩
      · simpa using hxy
      · rfl
    calc A.card ≤ (Finset.univ.image F).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset {e : Sym2 (Fin n) // ¬ e.IsDiag}).card := Finset.card_image_le
      _ = n.choose 2 := by
        rw [Finset.card_univ, Sym2.card_subtype_not_diag, Fintype.card_fin]
  obtain ⟨g⟩ : Nonempty ({a // a ∈ A} ↪ Fin (n.choose 2 + 1)) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_coe, Fintype.card_fin]; omega)
  let φ : Fin ((n+1).choose 2 + 1) → Fin (n.choose 2 + 1) :=
    fun a => if h : a ∈ A then g ⟨a, h⟩ else 0
  have φA : ∀ (a : Fin ((n+1).choose 2 + 1)) (ha : a ∈ A), φ a = g ⟨a, ha⟩ :=
    fun a ha => dif_pos ha
  have φinj : ∀ a ∈ A, ∀ b ∈ A, φ a = φ b → a = b := by
    intro a ha b hb hab
    rw [φA a ha, φA b hb] at hab
    exact congrArg Subtype.val (g.injective hab)
  let c' : Coloring n := fun e => φ (c (e.map ι))
  have c'pair : ∀ x y : Fin n, c' s(x, y) = φ (c s(ι x, ι y)) := fun _ _ => rfl
  refine ⟨c', ?_, ?_, ?_⟩
  · choose f0 hf0 using fun p => hsurj (f p) (hfv p)
    have f0inj : Function.Injective f0 := by
      intro p q hpq
      apply f.injective
      rw [← hf0 p, ← hf0 q, hpq]
    refine ⟨⟨f0, f0inj⟩, fun e e' he he' hne heq => hf e e' he he' hne ?_⟩
    have heq' : c' s(f0 (endpoints e).1, f0 (endpoints e).2) =
        c' s(f0 (endpoints e').1, f0 (endpoints e').2) := heq
    rw [c'pair, c'pair] at heq'
    have ne1 : f0 (endpoints e).1 ≠ f0 (endpoints e).2 :=
      fun h => endpoints_ne e (f0inj h)
    have ne2 : f0 (endpoints e').1 ≠ f0 (endpoints e').2 :=
      fun h => endpoints_ne e' (f0inj h)
    have key := φinj _ (memA ne1) _ (memA ne2) heq'
    simp only [hf0] at key
    exact key
  · rintro ⟨f', hf'⟩
    apply hfree
    refine ⟨f'.trans ⟨ι, hι⟩, fun e e' he he' hne heq => hf' e e' he he' hne ?_⟩
    have heq' : c s(ι (f' (endpoints e).1), ι (f' (endpoints e).2)) =
        c s(ι (f' (endpoints e').1), ι (f' (endpoints e').2)) := heq
    show c' s(f' (endpoints e).1, f' (endpoints e).2) =
      c' s(f' (endpoints e').1, f' (endpoints e').2)
    rw [c'pair, c'pair]
    exact congrArg φ heq'
  · have key : (Finset.univ.filter (fun a : Fin ((n+1).choose 2 + 1) =>
          ∃ u w : Fin (n+1), u ≠ w ∧ c s(u, w) = a)).card ≤
        (Finset.univ.filter (fun a : Fin (n.choose 2 + 1) =>
          ∃ u w : Fin n, u ≠ w ∧ c' s(u, w) = a)).card +
        (Finset.univ.filter (fun a : Fin ((n+1).choose 2 + 1) =>
          (∃ u : Fin (n+1), u ≠ v ∧ c s(v, u) = a) ∧
            ∀ x y : Fin (n+1), x ≠ y → c s(x, y) = a → x = v ∨ y = v)).card := by
      have hA' : A.card ≤ (Finset.univ.filter (fun a : Fin (n.choose 2 + 1) =>
          ∃ u w : Fin n, u ≠ w ∧ c' s(u, w) = a)).card := by
        rw [← Finset.card_image_of_injOn (f := φ) (s := A)
          (fun a ha b hb hab => φinj a ha b hb hab)]
        apply Finset.card_le_card
        intro b hb
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨x, y, hxy, rfl⟩ := (Finset.mem_filter.mp ha).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, y, hxy, c'pair x y⟩
      have hU : (Finset.univ.filter (fun a : Fin ((n+1).choose 2 + 1) =>
          ∃ u w : Fin (n+1), u ≠ w ∧ c s(u, w) = a)) ⊆
          A ∪ (Finset.univ.filter (fun a : Fin ((n+1).choose 2 + 1) =>
            (∃ u : Fin (n+1), u ≠ v ∧ c s(v, u) = a) ∧
              ∀ x y : Fin (n+1), x ≠ y → c s(x, y) = a → x = v ∨ y = v)) := by
        intro a ha
        obtain ⟨u, w, huw, rfl⟩ := (Finset.mem_filter.mp ha).2
        by_cases hmem : c s(u, w) ∈ A
        · exact Finset.mem_union_left _ hmem
        · apply Finset.mem_union_right
          have only : ∀ x y : Fin (n+1), x ≠ y → c s(x, y) = c s(u, w) → x = v ∨ y = v := by
            intro x y hxy hc
            by_contra hcon
            obtain ⟨hxv, hyv⟩ := not_or.mp hcon
            obtain ⟨x', hx'⟩ := hsurj x hxv
            obtain ⟨y', hy'⟩ := hsurj y hyv
            apply hmem
            rw [← hc, ← hx', ← hy']
            exact memA (fun h => hxy (by rw [← hx', ← hy', h]))
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, only⟩
          rcases only u w huw rfl with h | h
          · exact ⟨w, fun hw => huw (h.trans hw.symm), by rw [← h]⟩
          · exact ⟨u, fun hu => huw (hu.trans h.symm), by rw [← h, Sym2.eq_swap]⟩
      calc (Finset.univ.filter (fun a : Fin ((n+1).choose 2 + 1) =>
            ∃ u w : Fin (n+1), u ≠ w ∧ c s(u, w) = a)).card
          ≤ (A ∪ (Finset.univ.filter (fun a : Fin ((n+1).choose 2 + 1) =>
            (∃ u : Fin (n+1), u ≠ v ∧ c s(v, u) = a) ∧
              ∀ x y : Fin (n+1), x ≠ y → c s(x, y) = a → x = v ∨ y = v))).card :=
            Finset.card_le_card hU
        _ ≤ A.card + (Finset.univ.filter (fun a : Fin ((n+1).choose 2 + 1) =>
            (∃ u : Fin (n+1), u ≠ v ∧ c s(v, u) = a) ∧
              ∀ x y : Fin (n+1), x ≠ y → c s(x, y) = a → x = v ∨ y = v)).card :=
            Finset.card_union_le _ _
        _ ≤ _ := Nat.add_le_add_right hA' _
    unfold usedColors
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact key

theorem upper_bound_large (k t : ℕ) (hk : 2 ≤ k) (ht : 1 ≤ t) (htk : t ≤ k) (hbase : H2) :
    ∀ d : ℕ, ∀ c : Coloring (22*k+2*t+d),
      HasRainbow (t:=t) c (Finset.univ : Finset (Fin k)) →
      ¬ HasRainbow (t:=t) c (∅ : Finset (Fin k)) →
      2*usedColors c ≤ (2*k+t-2)*(2*(22*k+2*t+d)-(2*k+t)+1)+2 := by
  intro d
  induction d with
  | zero =>
    intro c hrain hfree
    exact hbase k t hk ht htk c hrain hfree
  | succ m ih =>
    show ∀ c : Coloring ((22*k+2*t+m)+1),
      HasRainbow (t:=t) c (Finset.univ : Finset (Fin k)) →
      ¬ HasRainbow (t:=t) c (∅ : Finset (Fin k)) →
      2*usedColors c ≤ (2*k+t-2)*(2*((22*k+2*t+m)+1)-(2*k+t)+1)+2
    intro c hrain hfree
    obtain ⟨f, hf⟩ := hrain
    obtain ⟨v, hv, hpriv⟩ :=
      deletion_step_le ((22*k+2*t+m)+1) k t hk ht (by omega) c f hf hfree
    obtain ⟨c', hr', hf', hcnt⟩ := delete_vertex c v f hv hf hfree
    have ih' := ih c' hr' hf'
    have e : 2*((22*k+2*t+m)+1)-(2*k+t)+1 = (2*(22*k+2*t+m)-(2*k+t)+1)+2 := by omega
    have expand := Nat.mul_add (2*k+t-2) (2*(22*k+2*t+m)-(2*k+t)+1) 2
    rw [e, expand]
    omega

theorem large_host_neutrality (n k t : ℕ) (hk : 2 ≤ k) (ht : 1 ≤ t) (htk : t ≤ k)
    (hn : 22*k+2*t ≤ n) (hbase : H2) :
    ∀ S : Finset (Fin k), antiRamsey n k t S = antiRamsey n k t ∅ := by
  apply (OMA.R_arxiv_2512_10676_R1.neutrality_iff_endpoints n k t).mpr
  apply le_antisymm
    (OMA.R_arxiv_2512_10676_R1.antiRamsey_antitone n k t (Finset.empty_subset Finset.univ))
  change sSup _ ≤ antiRamsey n k t Finset.univ
  apply csSup_le'
  rintro _ ⟨c, rfl, free⟩
  by_contra! h
  have matching := OMA.R_arxiv_2512_10676_R1.rainbow_above_sup c Finset.univ h
  obtain ⟨d, rfl⟩ : ∃ d, n = 22*k+2*t+d := ⟨n - (22*k+2*t), by omega⟩
  have up := upper_bound_large k t hk ht htk hbase d c matching free
  have bound := OMA.R_arxiv_2512_10676_R1.canonical_split_lower (n:=22*k+2*t+d) (k:=k) (t:=t)
    (by omega) ht (by omega)
  omega

theorem rep_edges {n : ℕ} (hn : 1 ≤ n) (c : Coloring n) (M : Finset (Sym2 (Fin n)))
    (hMdiag : ∀ z ∈ M, ¬ z.IsDiag)
    (hMinj : ∀ z1 ∈ M, ∀ z2 ∈ M, c z1 = c z2 → z1 = z2) :
    ∃ E : Finset (Sym2 (Fin n)),
      M ⊆ E ∧
      E.card = usedColors c ∧
      (∀ z ∈ E, ¬ z.IsDiag) ∧
      (∀ z1 ∈ E, ∀ z2 ∈ E, c z1 = c z2 → z1 = z2) := by
  classical
  let Colors : Finset (Fin (n.choose 2 + 1)) :=
    Finset.univ.filter (fun a => ∃ u v : Fin n, u ≠ v ∧ c s(u, v) = a)
  have hused : Colors.card = usedColors c := by
    unfold usedColors
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Colors]
  have hchoose : ∀ a : Fin (n.choose 2 + 1), ∃ z : Sym2 (Fin n),
      a ∈ Colors → ¬ z.IsDiag ∧ c z = a ∧ (∀ m ∈ M, c m = a → z = m) := by
    intro a
    by_cases hM : ∃ m ∈ M, c m = a
    · obtain ⟨m, hm, hcm⟩ := hM
      exact ⟨m, fun _ => ⟨hMdiag m hm, hcm,
        fun m' hm' hcm' => hMinj m hm m' hm' (hcm.trans hcm'.symm)⟩⟩
    · by_cases ha : a ∈ Colors
      · obtain ⟨u, v, huv, hcuv⟩ := (Finset.mem_filter.mp ha).2
        refine ⟨s(u, v), fun _ => ⟨?_, hcuv, fun m hm hcm => absurd ⟨m, hm, hcm⟩ hM⟩⟩
        simpa using huv
      · exact ⟨s(⟨0, hn⟩, ⟨0, hn⟩), fun h => absurd h ha⟩
  choose sel hsel using hchoose
  let E : Finset (Sym2 (Fin n)) := Colors.image sel
  have hsel_inj : Set.InjOn sel (Colors : Set (Fin (n.choose 2 + 1))) := by
    intro a1 ha1 a2 ha2 heq
    have c1 := (hsel a1 (Finset.mem_coe.mp ha1)).2.1
    have c2 := (hsel a2 (Finset.mem_coe.mp ha2)).2.1
    exact c1.symm.trans ((congrArg c heq).trans c2)
  refine ⟨E, ?_, ?_, ?_, ?_⟩
  · intro m hm
    have hm_nd := hMdiag m hm
    have hm_col : c m ∈ Colors := by
      refine Sym2.ind (fun x y hnd => ?_) m hm_nd
      have hxy : x ≠ y := by simpa using hnd
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, y, hxy, rfl⟩
    have hsm := (hsel (c m) hm_col).2.2 m hm rfl
    exact Finset.mem_image.mpr ⟨c m, hm_col, hsm⟩
  · rw [Finset.card_image_of_injOn hsel_inj, hused]
  · intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    exact (hsel a ha).1
  · intro z1 hz1 z2 hz2 heq
    obtain ⟨a1, ha1, rfl⟩ := Finset.mem_image.mp hz1
    obtain ⟨a2, ha2, rfl⟩ := Finset.mem_image.mp hz2
    have c1 := (hsel a1 ha1).2.1
    have c2 := (hsel a2 ha2).2.1
    have ha12 : a1 = a2 := c1.symm.trans (heq.trans c2)
    rw [ha12]

theorem p4_free_edges_le_card {V : Type} [DecidableEq V] :
    ∀ (m : ℕ) (X0 : Finset V) (E : Finset (Sym2 V)),
      X0.card = m →
      (∀ z ∈ E, ¬ z.IsDiag) →
      (∀ z ∈ E, ∀ v ∈ z, v ∈ X0) →
      (∀ a b c d : V, a ∈ X0 → b ∈ X0 → c ∈ X0 → d ∈ X0 →
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        s(a, b) ∈ E → s(b, c) ∈ E → s(c, d) ∈ E → False) →
      E.card ≤ X0.card := by
  classical
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro X0 E hm hdiag hends hno4
    let nb0 : V → Finset V := fun v => (X0.erase v).filter (fun u => s(v, u) ∈ E)
    by_cases hdeg2 : ∀ v ∈ X0, (nb0 v).card ≤ 2
    · let Pairs : Finset (V × V) :=
        X0.biUnion (fun v => (nb0 v).image (fun u => (v, u)))
      have hPairs_ub : Pairs.card ≤ 2 * X0.card := by
        calc Pairs.card ≤ ∑ v ∈ X0, ((nb0 v).image (fun u => (v, u))).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ v ∈ X0, (nb0 v).card := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
          _ ≤ X0.card • 2 := Finset.sum_le_card_nsmul X0 (fun v => (nb0 v).card) 2 hdeg2
          _ = 2 * X0.card := by rw [smul_eq_mul, mul_comm]
      let fib : Sym2 V → Finset (V × V) := fun z => Pairs.filter (fun p => s(p.1, p.2) = z)
      have hfib_disj : ∀ z1 ∈ E, ∀ z2 ∈ E, z1 ≠ z2 → Disjoint (fib z1) (fib z2) := by
        intro z1 _ z2 _ hne
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
      have hfib_card : ∀ z ∈ E, 2 ≤ (fib z).card := by
        intro z hz
        have hnd := hdiag z hz
        have hmem := hends z hz
        revert hnd hmem hz
        refine Sym2.ind (fun x y hz hnd hmem => ?_) z
        have hxy : x ≠ y := by simpa using hnd
        have hx : x ∈ X0 := hmem x (by simp)
        have hy : y ∈ X0 := hmem y (by simp)
        have hp1 : (x, y) ∈ fib s(x, y) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨x, hx, ?_⟩, rfl⟩
          refine Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨hxy.symm, hy⟩, hz⟩, rfl⟩
        have hp2 : (y, x) ∈ fib s(x, y) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨y, hy, ?_⟩, Sym2.eq_swap⟩
          refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨hxy, hx⟩, ?_⟩, rfl⟩
          rwa [Sym2.eq_swap]
        have hne_p : (x, y) ≠ (y, x) := fun h => hxy (Prod.mk.inj h).1
        have hsub : ({(x, y), (y, x)} : Finset (V × V)) ⊆ fib s(x, y) := by
          intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hp'
          · exact hp1
          · rw [Finset.mem_singleton.mp hp']
            exact hp2
        have hc := Finset.card_le_card hsub
        rwa [Finset.card_pair hne_p] at hc
      have hfib_sub : E.biUnion fib ⊆ Pairs := by
        intro p hp
        obtain ⟨z, _, hpz⟩ := Finset.mem_biUnion.mp hp
        exact (Finset.mem_filter.mp hpz).1
      have hPairs_lb : 2 * E.card ≤ Pairs.card := by
        have h1 : E.card • 2 ≤ ∑ z ∈ E, (fib z).card :=
          Finset.card_nsmul_le_sum E (fun z => (fib z).card) 2 hfib_card
        rw [← Finset.card_biUnion hfib_disj] at h1
        have h2 := Finset.card_le_card hfib_sub
        simp only [smul_eq_mul] at h1
        omega
      omega
    · push Not at hdeg2
      obtain ⟨v, hvX0, hv3⟩ := hdeg2
      have hNv_sub : nb0 v ⊆ X0.erase v := Finset.filter_subset _ _
      have hv_not_Nv : v ∉ nb0 v := fun h => (Finset.mem_erase.mp (hNv_sub h)).1 rfl
      have hins_sub : insert v (nb0 v) ⊆ X0 := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact hvX0
        · exact Finset.mem_of_mem_erase (hNv_sub hu')
      let X0' : Finset V := X0 \ insert v (nb0 v)
      let E' : Finset (Sym2 V) := E.filter (fun z => ∀ w ∈ z, w ∈ X0')
      have hX0'_card : X0'.card + (nb0 v).card + 1 = X0.card := by
        have h1 := Finset.card_sdiff_add_card_eq_card hins_sub
        rw [Finset.card_insert_of_notMem hv_not_Nv] at h1
        dsimp [X0']
        omega
      have pick_not2 : ∀ p q : V, ∃ y ∈ nb0 v, y ≠ p ∧ y ≠ q := by
        intro p q
        by_contra hno
        push Not at hno
        have hsub : nb0 v ⊆ {p, q} := by
          intro y hy
          by_cases hyp : y = p
          · simp [hyp]
          · simp [hno y hy hyp]
        have c1 := Finset.card_le_card hsub
        have c2 : ({p, q} : Finset V).card ≤ 2 := Finset.card_le_two
        omega
      have hE_sub : E ⊆ (nb0 v).image (fun u => s(v, u)) ∪ E' := by
        intro z hz
        have hnd := hdiag z hz
        have hmem := hends z hz
        revert hnd hmem hz
        refine Sym2.ind (fun x y hz hnd hmem => ?_) z
        have hxy : x ≠ y := by simpa using hnd
        have hx : x ∈ X0 := hmem x (by simp)
        have hy : y ∈ X0 := hmem y (by simp)
        by_cases hxv : x = v
        · subst hxv
          apply Finset.mem_union_left
          exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨hxy.symm, hy⟩, hz⟩, rfl⟩
        · by_cases hyv : y = v
          · subst hyv
            apply Finset.mem_union_left
            refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr
              ⟨Finset.mem_erase.mpr ⟨hxy, hx⟩, ?_⟩, Sym2.eq_swap⟩
            rwa [Sym2.eq_swap]
          · have hxNv : x ∉ nb0 v := by
              intro hxN
              have hvx : s(v, x) ∈ E := (Finset.mem_filter.mp hxN).2
              obtain ⟨q, hqN, hqx, hqy⟩ := pick_not2 x y
              have hqX0 : q ∈ X0 := Finset.mem_of_mem_erase (hNv_sub hqN)
              have hqv : q ≠ v := (Finset.mem_erase.mp (hNv_sub hqN)).1
              have hvq : s(v, q) ∈ E := (Finset.mem_filter.mp hqN).2
              have hyx : s(y, x) ∈ E := by rwa [Sym2.eq_swap]
              have hxv_e : s(x, v) ∈ E := by rwa [Sym2.eq_swap]
              exact hno4 y x v q hy hx hvX0 hqX0 hxy.symm hyv hqy.symm hxv hqx.symm hqv.symm
                hyx hxv_e hvq
            have hyNv : y ∉ nb0 v := by
              intro hyN
              have hvy : s(v, y) ∈ E := (Finset.mem_filter.mp hyN).2
              obtain ⟨q, hqN, hqy, hqx⟩ := pick_not2 y x
              have hqX0 : q ∈ X0 := Finset.mem_of_mem_erase (hNv_sub hqN)
              have hqv : q ≠ v := (Finset.mem_erase.mp (hNv_sub hqN)).1
              have hvq : s(v, q) ∈ E := (Finset.mem_filter.mp hqN).2
              have hyv_e : s(y, v) ∈ E := by rwa [Sym2.eq_swap]
              exact hno4 x y v q hx hy hvX0 hqX0 hxy hxv hqx.symm hyv hqy.symm hqv.symm
                hz hyv_e hvq
            apply Finset.mem_union_right
            refine Finset.mem_filter.mpr ⟨hz, ?_⟩
            intro w hw
            rcases Sym2.mem_iff.mp hw with rfl | rfl
            · exact Finset.mem_sdiff.mpr ⟨hx, by simp [hxv, hxNv]⟩
            · exact Finset.mem_sdiff.mpr ⟨hy, by simp [hyv, hyNv]⟩
      have hX0'_lt : X0'.card < m := by omega
      have hE'_le : E'.card ≤ X0'.card :=
        ih X0'.card hX0'_lt X0' E' rfl
          (fun z hz => hdiag z (Finset.mem_filter.mp hz).1)
          (fun z hz => (Finset.mem_filter.mp hz).2)
          (fun a b c d ha hb hc hd hab hac had hbc hbd hcd e1 e2 e3 =>
            hno4 a b c d (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp hb).1
              (Finset.mem_sdiff.mp hc).1 (Finset.mem_sdiff.mp hd).1
              hab hac had hbc hbd hcd
              (Finset.mem_filter.mp e1).1 (Finset.mem_filter.mp e2).1 (Finset.mem_filter.mp e3).1)
      have c1 := Finset.card_le_card hE_sub
      have c2 := Finset.card_union_le ((nb0 v).image (fun u => s(v, u))) E'
      have c3 : ((nb0 v).image (fun u => s(v, u))).card ≤ (nb0 v).card := Finset.card_image_le
      omega

theorem one_path_neutrality (n : ℕ) (hn : 6 ≤ n) :
    ∀ S : Finset (Fin 1), antiRamsey n 1 1 S = antiRamsey n 1 1 ∅ := by
  classical
  apply (OMA.R_arxiv_2512_10676_R1.neutrality_iff_endpoints n 1 1).mpr
  apply le_antisymm
    (OMA.R_arxiv_2512_10676_R1.antiRamsey_antitone n 1 1 (Finset.empty_subset Finset.univ))
  change sSup _ ≤ antiRamsey n 1 1 Finset.univ
  apply csSup_le'
  rintro _ ⟨c, rfl, hfree⟩
  by_contra! hgt
  have hrain := OMA.R_arxiv_2512_10676_R1.rainbow_above_sup c Finset.univ hgt
  have hlow := OMA.R_arxiv_2512_10676_R1.canonical_split_lower (n:=n) (k:=1) (t:=1)
    (by decide) (by decide) (by omega)
  obtain ⟨f, hf⟩ := hrain
  let me : Fin 3 → ForestEdge 1 1 := ![(Sum.inl (0, 0)), (Sum.inl (0, 2)), (Sum.inr 0)]
  have hme_ret : ∀ i : Fin 3, Retained (Finset.univ : Finset (Fin 1)) (me i) := by
    intro i
    fin_cases i
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact trivial
  have hme_inj : Function.Injective me := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd h (by decide)
  obtain ⟨u, hu0, hu1, hu_inj⟩ : ∃ u : Fin 3 × Fin 2 → Fin n,
      (∀ i, u (i, 0) = f (endpoints (me i)).1) ∧
      (∀ i, u (i, 1) = f (endpoints (me i)).2) ∧
      Function.Injective u := by
    refine ⟨fun p => f (if p.2 = 0 then (endpoints (me p.1)).1 else (endpoints (me p.1)).2),
      fun _ => rfl, fun _ => rfl, ?_⟩
    rintro ⟨i, b⟩ ⟨j, b'⟩ h
    have h' := f.injective h
    fin_cases i <;> fin_cases b <;> fin_cases j <;> fin_cases b' <;>
      first | rfl | exact absurd h' (by decide)
  let eM : Fin 3 → Sym2 (Fin n) := fun i => s(u (i, 0), u (i, 1))
  have heM_eq : ∀ i : Fin 3, eM i = s(f (endpoints (me i)).1, f (endpoints (me i)).2) := by
    intro i
    dsimp [eM]
    rw [hu0, hu1]
  let Mset : Finset (Sym2 (Fin n)) := Finset.univ.image eM
  have hMdiag : ∀ z ∈ Mset, ¬ z.IsDiag := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    have hne : u (i, 0) ≠ u (i, 1) := fun h => absurd (Prod.mk.inj (hu_inj h)).2 (by decide)
    simpa [eM] using hne
  have hMinj : ∀ z1 ∈ Mset, ∀ z2 ∈ Mset, c z1 = c z2 → z1 = z2 := by
    intro z1 hz1 z2 hz2 hc
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz1
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz2
    by_cases hij : i = j
    · rw [hij]
    · exfalso
      rw [heM_eq, heM_eq] at hc
      exact hf (me i) (me j) (hme_ret i) (hme_ret j) (fun e => hij (hme_inj e)) hc
  obtain ⟨E, hME, hEcard, hEdiag, hEinj⟩ := rep_edges (by omega) c Mset hMdiag hMinj
  have heM_E : ∀ i : Fin 3, eM i ∈ E :=
    fun i => hME (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  -- A P4 in E disjoint from eM isave contradicts hfree
  have no_p4_save : ∀ (isave : Fin 3) (p0 p1 p2 p3 : Fin n),
      p0 ≠ p1 → p0 ≠ p2 → p0 ≠ p3 → p1 ≠ p2 → p1 ≠ p3 → p2 ≠ p3 →
      (∀ b : Fin 2, p0 ≠ u (isave, b)) →
      (∀ b : Fin 2, p1 ≠ u (isave, b)) →
      (∀ b : Fin 2, p2 ≠ u (isave, b)) →
      (∀ b : Fin 2, p3 ≠ u (isave, b)) →
      s(p0, p1) ∈ E → s(p1, p2) ∈ E → s(p2, p3) ∈ E → False := by
    intro isave p0 p1 p2 p3 h01 h02 h03 h12 h13 h23 hp0 hp1 hp2 hp3 e01 e12 e23
    let g : ForestVertex 1 1 → Fin n :=
      Sum.elim (fun q => ![p0, p1, p2, p3] q.2) (fun q => u (isave, q.2))
    have hp_inj : Function.Injective ![p0, p1, p2, p3] := inj4 h01 h02 h03 h12 h13 h23
    have hdis : ∀ l : Fin 4, ∀ b : Fin 2, ![p0, p1, p2, p3] l ≠ u (isave, b) := by
      intro l
      fin_cases l
      · exact hp0
      · exact hp1
      · exact hp2
      · exact hp3
    have hginj : Function.Injective g := by
      rintro (⟨i, l⟩ | ⟨i, b⟩) (⟨j, l'⟩ | ⟨j, b'⟩) h
      · have hi : i = j := Subsingleton.elim i j
        subst hi
        exact congrArg (fun x => Sum.inl (i, x)) (hp_inj h)
      · exact absurd h (hdis l b')
      · exact absurd h.symm (hdis l' b)
      · have hi : i = j := Subsingleton.elim i j
        subst hi
        have hb : (isave, b) = (isave, b') := hu_inj h
        exact congrArg (fun x => Sum.inr (i, x)) (Prod.mk.inj hb).2
    have hgedge : ∀ e : ForestEdge 1 1, s(g (endpoints e).1, g (endpoints e).2) ∈ E := by
      rintro (⟨_, r⟩ | _)
      · fin_cases r
        · exact e01
        · exact e12
        · exact e23
      · exact heM_E isave
    refine hfree ⟨⟨g, hginj⟩, fun e e' _ _ hne heq => hne (edge_inj e e' ?_)⟩
    have hz := hEinj _ (hgedge e) _ (hgedge e') heq
    rcases Sym2.eq_iff.mp hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hginj h1, hginj h2⟩
    · exact Or.inr ⟨hginj h1, hginj h2⟩
  let W : Finset (Fin n) := Finset.univ.image u
  let X : Finset (Fin n) := Finset.univ \ W
  have hW_card : W.card = 6 := by
    rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ]
    decide
  have hX_card : X.card + 6 = n := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ W)
    rw [hW_card, Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  have fin3_avoid : ∀ i j : Fin 3, ∃ r : Fin 3, r ≠ i ∧ r ≠ j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
      | exact ⟨2, by decide, by decide⟩
      | exact ⟨1, by decide, by decide⟩
      | exact ⟨0, by decide, by decide⟩
  let flip2 : Fin 2 → Fin 2 := ![1, 0]
  have hflip_ne : ∀ b : Fin 2, flip2 b ≠ b := by intro b; fin_cases b <;> decide
  have heM_sym : ∀ (i : Fin 3) (b : Fin 2), s(u (i, flip2 b), u (i, b)) ∈ E := by
    intro i b
    fin_cases b
    · change s(u (i, 1), u (i, 0)) ∈ E
      rw [Sym2.eq_swap]
      exact heM_E i
    · exact heM_E i
  -- No edge in E between distinct matching pairs i ≠ j
  have no_WW_cross : ∀ (i j : Fin 3) (b b' : Fin 2), i ≠ j →
      s(u (i, b), u (j, b')) ∈ E → False := by
    intro i j b b' hij he
    obtain ⟨r, hri, hrj⟩ := fin3_avoid i j
    have u_ne : ∀ p q : Fin 3 × Fin 2, p ≠ q → u p ≠ u q := fun _ _ h e => h (hu_inj e)
    exact no_p4_save r (u (i, flip2 b)) (u (i, b)) (u (j, b')) (u (j, flip2 b'))
      (u_ne _ _ (fun h => hflip_ne b (Prod.mk.inj h).2))
      (u_ne _ _ (fun h => hij (Prod.mk.inj h).1))
      (u_ne _ _ (fun h => hij (Prod.mk.inj h).1))
      (u_ne _ _ (fun h => hij (Prod.mk.inj h).1))
      (u_ne _ _ (fun h => hij (Prod.mk.inj h).1))
      (u_ne _ _ (fun h => (hflip_ne b').symm (Prod.mk.inj h).2))
      (fun _ => u_ne _ _ (fun h => hri.symm (Prod.mk.inj h).1))
      (fun _ => u_ne _ _ (fun h => hri.symm (Prod.mk.inj h).1))
      (fun _ => u_ne _ _ (fun h => hrj.symm (Prod.mk.inj h).1))
      (fun _ => u_ne _ _ (fun h => hrj.symm (Prod.mk.inj h).1))
      (heM_sym i b) he (by
        have h := heM_sym j b'
        rwa [Sym2.eq_swap] at h)
  -- Partition X into X1 (touching W) and X0 (not touching W)
  let X1 : Finset (Fin n) := X.filter (fun x => ∃ w ∈ W, s(x, w) ∈ E)
  let X0 : Finset (Fin n) := X.filter (fun x => ∀ w ∈ W, s(x, w) ∉ E)
  have hX_split : X1.card + X0.card = X.card := by
    have hdj : Disjoint X1 X0 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx0
      obtain ⟨w, hw, he⟩ := (Finset.mem_filter.mp hx1).2
      exact (Finset.mem_filter.mp hx0).2 w hw he
    rw [← Finset.card_union_of_disjoint hdj]
    congr 1
    ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with h1 | h0
      · exact (Finset.mem_filter.mp h1).1
      · exact (Finset.mem_filter.mp h0).1
    · intro hx
      by_cases hw : ∃ w ∈ W, s(x, w) ∈ E
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hw⟩)
      · push Not at hw
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hw⟩)
  have x_ne_u : ∀ x ∈ X, ∀ p : Fin 3 × Fin 2, x ≠ u p := by
    intro x hx p e
    subst e
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_image_of_mem _ (Finset.mem_univ p))
  -- A vertex x ∈ X touches at most one matching pair i : Fin 3
  have x_one_pair : ∀ x ∈ X, ∀ (i j : Fin 3) (b b' : Fin 2), i ≠ j →
      s(x, u (i, b)) ∈ E → s(x, u (j, b')) ∈ E → False := by
    intro x hx i j b b' hij ei ej
    obtain ⟨r, hri, hrj⟩ := fin3_avoid i j
    have u_ne : ∀ p q : Fin 3 × Fin 2, p ≠ q → u p ≠ u q := fun _ _ h e => h (hu_inj e)
    have ei' : s(u (i, b), x) ∈ E := by rwa [Sym2.eq_swap]
    exact no_p4_save r (u (i, flip2 b)) (u (i, b)) x (u (j, b'))
      (u_ne _ _ (fun h => hflip_ne b (Prod.mk.inj h).2))
      (x_ne_u x hx _).symm
      (u_ne _ _ (fun h => hij (Prod.mk.inj h).1))
      (x_ne_u x hx _).symm
      (u_ne _ _ (fun h => hij (Prod.mk.inj h).1))
      (x_ne_u x hx _)
      (fun _ => u_ne _ _ (fun h => hri.symm (Prod.mk.inj h).1))
      (fun _ => u_ne _ _ (fun h => hri.symm (Prod.mk.inj h).1))
      (fun b0 => x_ne_u x hx (r, b0))
      (fun _ => u_ne _ _ (fun h => hrj.symm (Prod.mk.inj h).1))
      (heM_sym i b) ei' ej
  -- No edge in E between X1 and another vertex y ∈ X
  have no_X1_X : ∀ x ∈ X1, ∀ y ∈ X, x ≠ y → s(x, y) ∈ E → False := by
    intro x hx1 y hy hxy exy
    obtain ⟨hxX, w, hwW, exw⟩ := Finset.mem_filter.mp hx1
    obtain ⟨⟨i, b⟩, _, rfl⟩ := Finset.mem_image.mp hwW
    obtain ⟨r, hri, _⟩ := fin3_avoid i i
    have u_ne : ∀ p q : Fin 3 × Fin 2, p ≠ q → u p ≠ u q := fun _ _ h e => h (hu_inj e)
    have exw' : s(u (i, b), x) ∈ E := by rwa [Sym2.eq_swap]
    exact no_p4_save r (u (i, flip2 b)) (u (i, b)) x y
      (u_ne _ _ (fun h => hflip_ne b (Prod.mk.inj h).2))
      (x_ne_u x hxX _).symm (x_ne_u y hy _).symm
      (x_ne_u x hxX _).symm (x_ne_u y hy _).symm hxy
      (fun _ => u_ne _ _ (fun h => hri.symm (Prod.mk.inj h).1))
      (fun _ => u_ne _ _ (fun h => hri.symm (Prod.mk.inj h).1))
      (fun b0 => x_ne_u x hxX (r, b0))
      (fun b0 => x_ne_u y hy (r, b0))
      (heM_sym i b) exw' exy
  -- Bound X-W edges
  let X1i : Fin 3 → Finset (Fin n) :=
    fun i => X.filter (fun x => s(x, u (i, 0)) ∈ E ∨ s(x, u (i, 1)) ∈ E)
  let EXWi : Fin 3 → Finset (Sym2 (Fin n)) :=
    fun i => E.filter (fun z => ∃ x ∈ X1i i, z = s(x, u (i, 0)) ∨ z = s(x, u (i, 1)))
  have hX1i_disj : ∀ i ∈ (Finset.univ : Finset (Fin 3)), ∀ j ∈ (Finset.univ : Finset (Fin 3)),
      i ≠ j → Disjoint (X1i i) (X1i j) := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    obtain ⟨hxX, hi0 | hi1⟩ := Finset.mem_filter.mp hxi <;>
      obtain ⟨_, hj0 | hj1⟩ := Finset.mem_filter.mp hxj
    · exact x_one_pair x hxX i j 0 0 hij hi0 hj0
    · exact x_one_pair x hxX i j 0 1 hij hi0 hj1
    · exact x_one_pair x hxX i j 1 0 hij hi1 hj0
    · exact x_one_pair x hxX i j 1 1 hij hi1 hj1
  have hX1i_sum : ∑ i : Fin 3, (X1i i).card ≤ X1.card := by
    rw [← Finset.card_biUnion hX1i_disj]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hxX, h01⟩ := Finset.mem_filter.mp hxi
    refine Finset.mem_filter.mpr ⟨hxX, ?_⟩
    rcases h01 with h0 | h1
    · exact ⟨u (i, 0), Finset.mem_image_of_mem _ (Finset.mem_univ (i, 0)), h0⟩
    · exact ⟨u (i, 1), Finset.mem_image_of_mem _ (Finset.mem_univ (i, 1)), h1⟩
  have no_two_on_pair : ∀ (i : Fin 3) (x0 x1 : Fin n), x0 ∈ X → x1 ∈ X → x0 ≠ x1 →
      s(x0, u (i, 0)) ∈ E → s(x1, u (i, 1)) ∈ E → False := by
    intro i x0 x1 hx0 hx1 hx01 e0 e1
    obtain ⟨r, hri, _⟩ := fin3_avoid i i
    have u_ne : ∀ p q : Fin 3 × Fin 2, p ≠ q → u p ≠ u q := fun _ _ h e => h (hu_inj e)
    have e1' : s(u (i, 1), x1) ∈ E := by rwa [Sym2.eq_swap]
    exact no_p4_save r x0 (u (i, 0)) (u (i, 1)) x1
      (x_ne_u x0 hx0 _) (x_ne_u x0 hx0 _) hx01
      (u_ne _ _ (fun h => absurd (Prod.mk.inj h).2 (by decide)))
      (x_ne_u x1 hx1 _).symm (x_ne_u x1 hx1 _).symm
      (fun b0 => x_ne_u x0 hx0 (r, b0))
      (fun _ => u_ne _ _ (fun h => hri.symm (Prod.mk.inj h).1))
      (fun _ => u_ne _ _ (fun h => hri.symm (Prod.mk.inj h).1))
      (fun b0 => x_ne_u x1 hx1 (r, b0))
      e0 (heM_E i) e1'
  have hEXWi_card : ∀ i : Fin 3, (EXWi i).card ≤ (X1i i).card + 1 := by
    intro i
    by_cases hc1 : (X1i i).card ≤ 1
    · have hsub : EXWi i ⊆ (X1i i).image (fun x => s(x, u (i, 0))) ∪
          (X1i i).image (fun x => s(x, u (i, 1))) := by
        intro z hz
        obtain ⟨_, x, hx, h0 | h1⟩ := Finset.mem_filter.mp hz
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hx, h0.symm⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, h1.symm⟩)
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 : ((X1i i).image (fun x => s(x, u (i, 0)))).card ≤ (X1i i).card :=
        Finset.card_image_le
      have h3 : ((X1i i).image (fun x => s(x, u (i, 1)))).card ≤ (X1i i).card :=
        Finset.card_image_le
      omega
    · have hc2 : 2 ≤ (X1i i).card := by omega
      have hone_side : (∀ x ∈ X1i i, s(x, u (i, 1)) ∉ E) ∨ (∀ x ∈ X1i i, s(x, u (i, 0)) ∉ E) := by
        by_contra hboth
        push Not at hboth
        obtain ⟨⟨x1, hx1, he1⟩, ⟨x0, hx0, he0⟩⟩ := hboth
        have hx0X := (Finset.mem_filter.mp hx0).1
        have hx1X := (Finset.mem_filter.mp hx1).1
        by_cases heq : x0 = x1
        · subst heq
          obtain ⟨y, -, hyne⟩ := emb_of_card ((X1i i).erase x0) 1 (by
            rw [Finset.card_erase_of_mem hx0]; omega)
          have hy_er := hyne 0
          have hy_ne : y 0 ≠ x0 := Finset.ne_of_mem_erase hy_er
          obtain ⟨hyX, hy0 | hy1⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hy_er)
          · exact no_two_on_pair i (y 0) x0 hyX hx0X hy_ne hy0 he1
          · exact no_two_on_pair i x0 (y 0) hx0X hyX hy_ne.symm he0 hy1
        · exact no_two_on_pair i x0 x1 hx0X hx1X heq he0 he1
      rcases hone_side with hno1 | hno0
      · have hsub : EXWi i ⊆ (X1i i).image (fun x => s(x, u (i, 0))) := by
          intro z hz
          obtain ⟨_, x, hx, h0 | h1⟩ := Finset.mem_filter.mp hz
          · exact Finset.mem_image.mpr ⟨x, hx, h0.symm⟩
          · exact absurd (h1 ▸ (Finset.mem_filter.mp hz).1) (hno1 x hx)
        have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
        omega
      · have hsub : EXWi i ⊆ (X1i i).image (fun x => s(x, u (i, 1))) := by
          intro z hz
          obtain ⟨_, x, hx, h0 | h1⟩ := Finset.mem_filter.mp hz
          · exact absurd (h0 ▸ (Finset.mem_filter.mp hz).1) (hno0 x hx)
          · exact Finset.mem_image.mpr ⟨x, hx, h1.symm⟩
        have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
        omega
  -- Bound X0-X0 edges
  let EX0 : Finset (Sym2 (Fin n)) := E.filter (fun z => ∀ v ∈ z, v ∈ X0)
  have hEX0_card : EX0.card ≤ X0.card := by
    refine p4_free_edges_le_card X0.card X0 EX0 rfl
      (fun z hz => hEdiag z (Finset.mem_filter.mp hz).1)
      (fun z hz => (Finset.mem_filter.mp hz).2) ?_
    intro a b c' d ha hb hc hd hab hac had hbc hbd hcd e1 e2 e3
    have haX := (Finset.mem_filter.mp ha).1
    have hbX := (Finset.mem_filter.mp hb).1
    have hcX := (Finset.mem_filter.mp hc).1
    have hdX := (Finset.mem_filter.mp hd).1
    exact no_p4_save 0 a b c' d hab hac had hbc hbd hcd
      (fun b0 => x_ne_u a haX (0, b0)) (fun b0 => x_ne_u b hbX (0, b0))
      (fun b0 => x_ne_u c' hcX (0, b0)) (fun b0 => x_ne_u d hdX (0, b0))
      (Finset.mem_filter.mp e1).1 (Finset.mem_filter.mp e2).1 (Finset.mem_filter.mp e3).1
  -- Cover all of E by Mset ∪ biUnion EXWi ∪ EX0
  have hE_cover : E ⊆ Mset ∪ Finset.univ.biUnion EXWi ∪ EX0 := by
    intro z hz
    have hnd := hEdiag z hz
    revert hnd hz
    refine Sym2.ind (fun x y hz hnd => ?_) z
    have hxy : x ≠ y := by simpa using hnd
    by_cases hxW : x ∈ W <;> by_cases hyW : y ∈ W
    · obtain ⟨⟨i, b⟩, _, rfl⟩ := Finset.mem_image.mp hxW
      obtain ⟨⟨j, b'⟩, _, rfl⟩ := Finset.mem_image.mp hyW
      by_cases hij : i = j
      · subst hij
        apply Finset.mem_union_left
        apply Finset.mem_union_left
        have hbb' : b ≠ b' := fun e => hxy (by rw [e])
        have heq_e : s(u (i, b), u (i, b')) = eM i := by
          fin_cases b <;> fin_cases b'
          · exact absurd rfl hbb'
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hbb'
        rw [heq_e]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      · exact absurd hz (no_WW_cross i j b b' hij)
    · obtain ⟨⟨i, b⟩, _, rfl⟩ := Finset.mem_image.mp hxW
      have hyX : y ∈ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyW⟩
      have hz' : s(y, u (i, b)) ∈ E := by rwa [Sym2.eq_swap]
      apply Finset.mem_union_left
      apply Finset.mem_union_right
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hz, y, ?_⟩⟩
      fin_cases b
      · exact ⟨Finset.mem_filter.mpr ⟨hyX, Or.inl hz'⟩, Or.inl Sym2.eq_swap⟩
      · exact ⟨Finset.mem_filter.mpr ⟨hyX, Or.inr hz'⟩, Or.inr Sym2.eq_swap⟩
    · obtain ⟨⟨i, b⟩, _, rfl⟩ := Finset.mem_image.mp hyW
      have hxX : x ∈ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxW⟩
      apply Finset.mem_union_left
      apply Finset.mem_union_right
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hz, x, ?_⟩⟩
      fin_cases b
      · exact ⟨Finset.mem_filter.mpr ⟨hxX, Or.inl hz⟩, Or.inl rfl⟩
      · exact ⟨Finset.mem_filter.mpr ⟨hxX, Or.inr hz⟩, Or.inr rfl⟩
    · have hxX : x ∈ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxW⟩
      have hyX : y ∈ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyW⟩
      have hx0 : x ∈ X0 := by
        refine Finset.mem_filter.mpr ⟨hxX, fun w hw hexw => ?_⟩
        exact no_X1_X x (Finset.mem_filter.mpr ⟨hxX, w, hw, hexw⟩) y hyX hxy hz
      have hy0 : y ∈ X0 := by
        refine Finset.mem_filter.mpr ⟨hyX, fun w hw heyw => ?_⟩
        have hz' : s(y, x) ∈ E := by rwa [Sym2.eq_swap]
        exact no_X1_X y (Finset.mem_filter.mpr ⟨hyX, w, hw, heyw⟩) x hxX hxy.symm hz'
      apply Finset.mem_union_right
      refine Finset.mem_filter.mpr ⟨hz, fun v hv => ?_⟩
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact hx0
      · exact hy0
  have cM : Mset.card ≤ 3 := by
    calc Mset.card ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_image_le
      _ = 3 := by simp
  have cEXW : (Finset.univ.biUnion EXWi).card ≤ X1.card + 3 := by
    have h1 : (Finset.univ.biUnion EXWi).card ≤ ∑ i : Fin 3, (EXWi i).card :=
      Finset.card_biUnion_le
    have b0 := hEXWi_card 0
    have b1 := hEXWi_card 1
    have b2 := hEXWi_card 2
    rw [Fin.sum_univ_three] at h1 hX1i_sum
    omega
  have cTot := Finset.card_le_card hE_cover
  have u1 := Finset.card_union_le (Mset ∪ Finset.univ.biUnion EXWi) EX0
  have u2 := Finset.card_union_le Mset (Finset.univ.biUnion EXWi)
  omega

theorem matching_equiv_step {n k t : ℕ} (c : Coloring n) :
    HasRainbow (k := k + 1) (t := t) c Finset.univ ↔
      HasRainbow (k := k) (t := t + 2) c Finset.univ := by
  let φV : ForestVertex k (t + 2) → ForestVertex (k + 1) t
    | .inl (i, l) => .inl (i.castSucc, l)
    | .inr (j, b) =>
        if hj : j.val < t then .inr (⟨j.val, hj⟩, b)
        else if j.val = t then .inl (Fin.last k, if b = 0 then 0 else 1)
        else .inl (Fin.last k, if b = 0 then 2 else 3)
  let ψV : ForestVertex (k + 1) t → ForestVertex k (t + 2)
    | .inl (i, l) =>
        if hi : i.val < k then .inl (⟨i.val, hi⟩, l)
        else
          if l = 0 then .inr (⟨t, by omega⟩, 0)
          else if l = 1 then .inr (⟨t, by omega⟩, 1)
          else if l = 2 then .inr (⟨t + 1, by omega⟩, 0)
          else .inr (⟨t + 1, by omega⟩, 1)
    | .inr (j, b) => .inr (⟨j.val, by omega⟩, b)
  have hleftV : Function.LeftInverse ψV φV := by
    rintro (⟨i, l⟩ | ⟨j, b⟩)
    · dsimp [φV, ψV]
      exact if_pos i.isLt
    · dsimp [φV]
      by_cases hj : j.val < t
      · rw [dif_pos hj]
      · rw [dif_neg hj]
        by_cases hj0 : j.val = t
        · rw [if_pos hj0]
          dsimp [ψV]
          rw [dif_neg (Nat.lt_irrefl k)]
          fin_cases b
          · exact congrArg (fun z => Sum.inr (z, 0)) (Fin.ext hj0.symm)
          · exact congrArg (fun z => Sum.inr (z, 1)) (Fin.ext hj0.symm)
        · rw [if_neg hj0]
          dsimp [ψV]
          have hj1 : j.val = t + 1 := by omega
          rw [dif_neg (Nat.lt_irrefl k)]
          fin_cases b
          · exact congrArg (fun z => Sum.inr (z, 0)) (Fin.ext hj1.symm)
          · exact congrArg (fun z => Sum.inr (z, 1)) (Fin.ext hj1.symm)
  have hrightV : Function.LeftInverse φV ψV := by
    rintro (⟨i, l⟩ | ⟨j, b⟩)
    · dsimp [ψV]
      by_cases hi : i.val < k
      · rw [dif_pos hi]
        dsimp [φV]
      · rw [dif_neg hi]
        have hik : i = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
        subst hik
        fin_cases l
        · dsimp [φV]
          rw [dif_neg (by omega), if_pos rfl]
        · dsimp [φV]
          rw [dif_neg (by omega), if_pos rfl]
        · dsimp [φV]
          rw [dif_neg (by omega), if_neg (by omega)]
        · dsimp [φV]
          rw [dif_neg (by omega), if_neg (by omega)]
    · dsimp [ψV, φV]
      exact if_pos j.isLt
  let φE : ForestEdge k (t + 2) → ForestEdge (k + 1) t
    | .inl (i, r) => .inl (i.castSucc, r)
    | .inr j =>
        if hj : j.val < t then .inr ⟨j.val, hj⟩
        else if j.val = t then .inl (Fin.last k, 0)
        else .inl (Fin.last k, 2)
  let ψE : ForestEdge (k + 1) t → ForestEdge k (t + 2)
    | .inl (i, r) =>
        if hi : i.val < k then .inl (⟨i.val, hi⟩, r)
        else if r = 0 then .inr ⟨t, by omega⟩
        else .inr ⟨t + 1, by omega⟩
    | .inr j => .inr ⟨j.val, by omega⟩
  have hφE_ret : ∀ e : ForestEdge k (t + 2),
      Retained Finset.univ e → Retained Finset.univ (φE e) := by
    rintro (⟨i, r⟩ | j) hr
    · fin_cases r
      · exact Or.inl (by decide)
      · exfalso
        rcases hr with h | h
        · exact h rfl
        · exact h (Finset.mem_univ i)
      · exact Or.inl (by decide)
    · dsimp [φE]
      by_cases hj : j.val < t
      · rw [dif_pos hj]
        exact trivial
      · rw [dif_neg hj]
        by_cases hj0 : j.val = t
        · rw [if_pos hj0]
          exact Or.inl (by decide)
        · rw [if_neg hj0]
          exact Or.inl (by decide)
  have hψE_ret : ∀ e : ForestEdge (k + 1) t,
      Retained Finset.univ e → Retained Finset.univ (ψE e) := by
    rintro (⟨i, r⟩ | _) hr
    · dsimp [ψE]
      by_cases hi : i.val < k
      · rw [dif_pos hi]
        fin_cases r
        · exact Or.inl (by decide)
        · exfalso
          rcases hr with h | h
          · exact h rfl
          · exact h (Finset.mem_univ i)
        · exact Or.inl (by decide)
      · rw [dif_neg hi]
        split_ifs <;> exact trivial
    · exact trivial
  have hφE_left : ∀ e : ForestEdge k (t + 2), Retained Finset.univ e → ψE (φE e) = e := by
    rintro (⟨i, _⟩ | j) _
    · dsimp [φE, ψE]
      exact if_pos i.isLt
    · dsimp [φE]
      by_cases hj : j.val < t
      · rw [dif_pos hj]
      · rw [dif_neg hj]
        by_cases hj0 : j.val = t
        · rw [if_pos hj0]
          dsimp [ψE]
          rw [dif_neg (Nat.lt_irrefl k)]
          exact congrArg Sum.inr (Fin.ext hj0.symm)
        · rw [if_neg hj0]
          dsimp [ψE]
          rw [dif_neg (Nat.lt_irrefl k)]
          exact congrArg Sum.inr (Fin.ext (show t + 1 = j.val by omega))
  have hψE_left : ∀ e : ForestEdge (k + 1) t, Retained Finset.univ e → φE (ψE e) = e := by
    rintro (⟨i, r⟩ | j) hr
    · dsimp [ψE]
      by_cases hi : i.val < k
      · rw [dif_pos hi]
        dsimp [φE]
      · rw [dif_neg hi]
        have hik : i = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
        subst hik
        fin_cases r
        · dsimp [φE]
          rw [dif_neg (by omega), if_pos rfl]
        · exfalso
          rcases hr with h | h
          · exact h rfl
          · exact h (Finset.mem_univ _)
        · dsimp [φE]
          rw [dif_neg (by omega), if_neg (by omega)]
    · dsimp [ψE, φE]
      exact if_pos j.isLt
  have hφ_end : ∀ e : ForestEdge k (t + 2), Retained Finset.univ e →
      endpoints (φE e) = (φV (endpoints e).1, φV (endpoints e).2) := by
    rintro (⟨_, _⟩ | j) _
    · rfl
    · dsimp only [φE]
      by_cases hj : j.val < t
      · rw [dif_pos hj]
        dsimp [endpoints, φV]
        rw [dif_pos hj, dif_pos hj]
      · rw [dif_neg hj]
        by_cases hj0 : j.val = t
        · rw [if_pos hj0]
          dsimp [endpoints, φV]
          rw [dif_neg hj, dif_neg hj, if_pos hj0, if_pos hj0]
        · rw [if_neg hj0]
          dsimp [endpoints, φV]
          rw [dif_neg hj, dif_neg hj, if_neg hj0, if_neg hj0]
  have hψ_end : ∀ e : ForestEdge (k + 1) t, Retained Finset.univ e →
      endpoints (ψE e) = (ψV (endpoints e).1, ψV (endpoints e).2) := by
    rintro (⟨i, r⟩ | _) hr
    · dsimp only [ψE]
      by_cases hi : i.val < k
      · rw [dif_pos hi]
        dsimp [endpoints, ψV]
        rw [dif_pos hi, dif_pos hi]
      · rw [dif_neg hi]
        fin_cases r
        · change endpoints (if (0 : Fin 3) = 0 then Sum.inr ⟨t, _⟩ else Sum.inr ⟨t + 1, _⟩) =
            (ψV (Sum.inl (i, 0)), ψV (Sum.inl (i, 1)))
          rw [if_pos rfl]
          dsimp [endpoints, ψV]
          rw [dif_neg hi, dif_neg hi]
        · exfalso
          rcases hr with h | h
          · exact h rfl
          · exact h (Finset.mem_univ i)
        · change endpoints (if (2 : Fin 3) = 0 then Sum.inr ⟨t, _⟩ else Sum.inr ⟨t + 1, _⟩) =
            (ψV (Sum.inl (i, 2)), ψV (Sum.inl (i, 3)))
          rw [if_neg (by decide)]
          dsimp [endpoints, ψV]
          rw [dif_neg hi, dif_neg hi]
    · rfl
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨(Function.Embedding.mk φV hleftV.injective).trans f, fun e e' he he' hne heq => ?_⟩
    apply hf (φE e) (φE e') (hφE_ret e he) (hφE_ret e' he')
      (fun eq => hne ((hφE_left e he).symm.trans ((congrArg ψE eq).trans (hφE_left e' he'))))
    dsimp only at heq ⊢
    rw [hφ_end e he, hφ_end e' he']
    exact heq
  · rintro ⟨f, hf⟩
    refine ⟨(Function.Embedding.mk ψV hrightV.injective).trans f, fun e e' he he' hne heq => ?_⟩
    apply hf (ψE e) (ψE e') (hψE_ret e he) (hψE_ret e' he')
      (fun eq => hne ((hψE_left e he).symm.trans ((congrArg φE eq).trans (hψE_left e' he'))))
    dsimp only at heq ⊢
    rw [hψ_end e he, hψ_end e' he']
    exact heq

theorem antiRamsey_univ_step (n k t : ℕ) :
    antiRamsey n (k + 1) t Finset.univ = antiRamsey n k (t + 2) Finset.univ := by
  unfold antiRamsey
  congr 1
  ext m
  constructor
  · rintro ⟨c, rfl, h⟩
    exact ⟨c, rfl, fun hr => h ((matching_equiv_step c).mpr hr)⟩
  · rintro ⟨c, rfl, h⟩
    exact ⟨c, rfl, fun hr => h ((matching_equiv_step c).mp hr)⟩

theorem spanning_arith (k t u a : ℕ) (ht : 1 ≤ t) (hgt : a < u)
    (hlow : (2 * (2 * (k + 1) + t) - 3).choose 2 + 1 ≤ a)
    (hup : u ≤ (4 * k).choose 2 + (t + 2) + k * (4 * t + 8)) : False := by
  have hchoose2 : ∀ m : ℕ, m.choose 2 * 2 = m * (m - 1) := fun m => by
    rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self m).two_dvd]
  have h2s : 2 * (2 * (k + 1) + t) - 3 = 4 * k + 2 * t + 1 := by omega
  rw [h2s] at hlow
  have hlow2 := hchoose2 (4 * k + 2 * t + 1)
  have hm1 : 4 * k + 2 * t + 1 - 1 = 4 * k + 2 * t := by omega
  rw [hm1] at hlow2
  by_cases hk0 : k = 0
  · subst hk0
    have z1 : 4 * 0 + 2 * t + 1 = 2 * t + 1 := by omega
    have z2 : 4 * 0 + 2 * t = 2 * t := by omega
    have z3 : (4 * 0).choose 2 = 0 := by decide
    rw [z1] at hlow hlow2
    rw [z2] at hlow2
    rw [z3] at hup
    nlinarith [hlow, hgt, hlow2, hup, ht]
  · have h4k2 := hchoose2 (4 * k)
    have h4km1 : 4 * k - 1 + 1 = 4 * k := by omega
    have h4k_sq : (4 * k) * (4 * k - 1) + 4 * k = 16 * k ^ 2 := by
      nlinarith [congrArg (fun x => (4 * k) * x) h4km1]
    have hk1 : 1 ≤ k := by omega
    have hkt : k ≤ k * t := by nlinarith [hk1, ht]
    nlinarith [hlow, hgt, hlow2, hup, h4k2, h4k_sq, hk1, ht, hkt]

theorem spanning_step (k t : ℕ) (ht : 1 ≤ t)
    (ih : antiRamsey (4 * (k + 1) + 2 * t) k (t + 2) Finset.univ =
      antiRamsey (4 * (k + 1) + 2 * t) k (t + 2) ∅) :
    antiRamsey (4 * (k + 1) + 2 * t) (k + 1) t Finset.univ =
      antiRamsey (4 * (k + 1) + 2 * t) (k + 1) t ∅ := by
  classical
  let n := 4 * (k + 1) + 2 * t
  apply le_antisymm
    (OMA.R_arxiv_2512_10676_R1.antiRamsey_antitone n (k + 1) t (Finset.empty_subset Finset.univ))
  change sSup _ ≤ antiRamsey n (k + 1) t Finset.univ
  apply csSup_le'
  rintro _ ⟨c, rfl, hfree⟩
  by_contra! hgt
  have hlow := OMA.R_arxiv_2512_10676_R1.canonical_clique_lower (n := n) (k := k + 1) (t := t)
    (by omega) ht (by dsimp [n]; omega)
  have hgt0 : antiRamsey n k (t + 2) ∅ < usedColors c := by
    have hstep := antiRamsey_univ_step n k t
    dsimp [n] at hstep ih hgt ⊢
    omega
  obtain ⟨f, hf⟩ := OMA.R_arxiv_2512_10676_R1.rainbow_above_sup c (∅ : Finset (Fin k)) hgt0
  have hret0 : ∀ e : ForestEdge k (t + 2), Retained (∅ : Finset (Fin k)) e := by
    rintro (⟨i, _⟩ | _)
    · exact Or.inr (fun h => absurd h (by simp))
    · exact trivial
  let fe : ForestEdge k (t + 2) → Sym2 (Fin n) :=
    fun e => s(f (endpoints e).1, f (endpoints e).2)
  let Mset : Finset (Sym2 (Fin n)) := Finset.univ.image fe
  have hMdiag : ∀ z ∈ Mset, ¬ z.IsDiag := by
    intro z hz
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hz
    have hne : f (endpoints e).1 ≠ f (endpoints e).2 :=
      fun h => endpoints_ne e (f.injective h)
    simpa [fe] using hne
  have hMinj : ∀ z1 ∈ Mset, ∀ z2 ∈ Mset, c z1 = c z2 → z1 = z2 := by
    intro z1 hz1 z2 hz2 hc
    obtain ⟨e1, _, rfl⟩ := Finset.mem_image.mp hz1
    obtain ⟨e2, _, rfl⟩ := Finset.mem_image.mp hz2
    by_cases he : e1 = e2
    · rw [he]
    · exact absurd hc (hf e1 e2 (hret0 e1) (hret0 e2) he)
  obtain ⟨E, hME, hEcard, hEdiag, hEinj⟩ := rep_edges (by dsimp [n]; omega) c Mset hMdiag hMinj
  have hf_surj : ∀ x : Fin n, ∃ p : ForestVertex k (t + 2), f p = x := by
    intro x
    have hcard : (Finset.univ.image f).card = n := by
      rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ]
      simp [ForestVertex, n]
      omega
    have huniv : Finset.univ.image f = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hcard)
    have hx : x ∈ Finset.univ.image f := by rw [huniv]; exact Finset.mem_univ x
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hx
    exact ⟨p, hp⟩
  let E0 : Finset (Sym2 (ForestVertex k (t + 2))) :=
    Finset.univ.filter (fun z => ¬ z.IsDiag ∧ z.map f ∈ E)
  have hE_sub : E ⊆ E0.image (fun z => z.map f) := by
    intro w hw
    have hnd := hEdiag w hw
    revert hnd hw
    refine Sym2.ind (fun x y hw hnd => ?_) w
    have hxy : x ≠ y := by simpa using hnd
    obtain ⟨p, rfl⟩ := hf_surj x
    obtain ⟨q, rfl⟩ := hf_surj y
    have hpq : p ≠ q := fun e => hxy (congrArg f e)
    refine Finset.mem_image.mpr ⟨s(p, q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hw⟩, rfl⟩
    simpa using hpq
  have hE_le_E0 : E.card ≤ E0.card :=
    (Finset.card_le_card hE_sub).trans Finset.card_image_le
  have hf_edge_E0 : ∀ e : ForestEdge k (t + 2), s((endpoints e).1, (endpoints e).2) ∈ E0 := by
    intro e
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
      hME (Finset.mem_image_of_mem fe (Finset.mem_univ e))⟩
    simpa using endpoints_ne e
  have no_emb : ∀ g : ForestVertex (k + 1) t → ForestVertex k (t + 2),
      Function.Injective g →
      (∀ e : ForestEdge (k + 1) t, s(g (endpoints e).1, g (endpoints e).2) ∈ E0) → False := by
    intro g hginj hgedge
    let gf : ForestVertex (k + 1) t ↪ Fin n :=
      ⟨fun p => f (g p), fun p q h => hginj (f.injective h)⟩
    have hgE : ∀ e : ForestEdge (k + 1) t, s(gf (endpoints e).1, gf (endpoints e).2) ∈ E :=
      fun e => (Finset.mem_filter.mp (hgedge e)).2.2
    refine hfree ⟨gf, fun e e' _ _ hne heq => hne (edge_inj e e' ?_)⟩
    have hz := hEinj _ (hgE e) _ (hgE e') heq
    rcases Sym2.eq_iff.mp hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨gf.injective h1, gf.injective h2⟩
    · exact Or.inr ⟨gf.injective h1, gf.injective h2⟩
  let flip2 : Fin 2 → Fin 2 := ![1, 0]
  have hflip_ne : ∀ b : Fin 2, flip2 b ≠ b := by intro b; fin_cases b <;> decide
  have hP2_E0 : ∀ (j : Fin (t + 2)) (b : Fin 2),
      s((Sum.inr (j, flip2 b) : ForestVertex k (t + 2)), Sum.inr (j, b)) ∈ E0 := by
    intro j b
    fin_cases b
    · change s(Sum.inr (j, 1), Sum.inr (j, 0)) ∈ E0
      rw [Sym2.eq_swap]
      exact hf_edge_E0 (.inr j)
    · exact hf_edge_E0 (.inr j)
  have hP4_E0 : ∀ (i : Fin k) (r : Fin 3),
      s((Sum.inl (i, r.castSucc) : ForestVertex k (t + 2)), Sum.inl (i, r.succ)) ∈ E0 :=
    fun i r => hf_edge_E0 (.inl (i, r))
  have pick_rem_t : ∀ (j1 j2 : Fin (t + 2)), j1 ≠ j2 →
      ∃ y : Fin t → Fin (t + 2), Function.Injective y ∧
        (∀ r, y r ≠ j1) ∧ (∀ r, y r ≠ j2) := by
    intro j1 j2 hj12
    have hcard_rem : t ≤ ((Finset.univ : Finset (Fin (t + 2))) \ {j1, j2}).card := by
      have hsub : ({j1, j2} : Finset (Fin (t + 2))) ⊆ Finset.univ := Finset.subset_univ _
      have h1 := Finset.card_sdiff_add_card_eq_card hsub
      rw [Finset.card_pair hj12, Finset.card_univ, Fintype.card_fin] at h1
      omega
    obtain ⟨y, hyinj, hymem⟩ :=
      emb_of_card ((Finset.univ : Finset (Fin (t + 2))) \ {j1, j2}) t hcard_rem
    exact ⟨y, hyinj,
      fun r e => (Finset.mem_sdiff.mp (hymem r)).2 (by simp [e]),
      fun r e => (Finset.mem_sdiff.mp (hymem r)).2 (by simp [e])⟩
  have inr_ne : ∀ p q : Fin (t + 2) × Fin 2, p ≠ q →
      (Sum.inr p : ForestVertex k (t + 2)) ≠ Sum.inr q :=
    fun _ _ h e => h (Sum.inr.inj e)
  have inl_ne : ∀ p q : Fin k × Fin 4, p ≠ q →
      (Sum.inl p : ForestVertex k (t + 2)) ≠ Sum.inl q :=
    fun _ _ h e => h (Sum.inl.inj e)
  -- No edge in E0 between distinct P2 pairs j1 ≠ j2
  have no_V2_cross : ∀ (j1 j2 : Fin (t + 2)) (b1 b2 : Fin 2), j1 ≠ j2 →
      s((Sum.inr (j1, b1) : ForestVertex k (t + 2)), Sum.inr (j2, b2)) ∈ E0 → False := by
    intro j1 j2 b1 b2 hj12 he12
    obtain ⟨y, hyinj, hy1, hy2⟩ := pick_rem_t j1 j2 hj12
    let pnew : Fin 4 → ForestVertex k (t + 2) :=
      ![Sum.inr (j1, flip2 b1), Sum.inr (j1, b1), Sum.inr (j2, b2), Sum.inr (j2, flip2 b2)]
    have hpnew_inj : Function.Injective pnew := inj4
      (inr_ne _ _ (fun h => hflip_ne b1 (Prod.mk.inj h).2))
      (inr_ne _ _ (fun h => hj12 (Prod.mk.inj h).1))
      (inr_ne _ _ (fun h => hj12 (Prod.mk.inj h).1))
      (inr_ne _ _ (fun h => hj12 (Prod.mk.inj h).1))
      (inr_ne _ _ (fun h => hj12 (Prod.mk.inj h).1))
      (inr_ne _ _ (fun h => (hflip_ne b2).symm (Prod.mk.inj h).2))
    let g : ForestVertex (k + 1) t → ForestVertex k (t + 2)
      | .inl (i, l) => if hi : i.val < k then .inl (⟨i.val, hi⟩, l) else pnew l
      | .inr (r, b) => .inr (y r, b)
    have hpnew_not_inl : ∀ (p : Fin k × Fin 4) (l : Fin 4), Sum.inl p ≠ pnew l :=
      fun _ => fin4_cases _ Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr
    have hpnew_not_y : ∀ (r : Fin t) (b : Fin 2) (l : Fin 4),
        pnew l ≠ Sum.inr (y r, b) :=
      fun r b => fin4_cases _
        (fun e => (hy1 r).symm (Prod.mk.inj (Sum.inr.inj e)).1)
        (fun e => (hy1 r).symm (Prod.mk.inj (Sum.inr.inj e)).1)
        (fun e => (hy2 r).symm (Prod.mk.inj (Sum.inr.inj e)).1)
        (fun e => (hy2 r).symm (Prod.mk.inj (Sum.inr.inj e)).1)
    refine no_emb g ?_ ?_
    · rintro (⟨i, l⟩ | ⟨r, b⟩) (⟨i', l'⟩ | ⟨r', b'⟩) h
      · dsimp [g] at h
        by_cases hi : i.val < k <;> by_cases hi' : i'.val < k
        · rw [dif_pos hi, dif_pos hi'] at h
          obtain ⟨e1, e2⟩ := Prod.mk.inj (Sum.inl.inj h)
          have hii' : i = i' := Fin.ext (congrArg (fun z : Fin k => z.val) e1)
          rw [hii', e2]
        · rw [dif_pos hi, dif_neg hi'] at h
          exact absurd h (hpnew_not_inl _ l')
        · rw [dif_neg hi, dif_pos hi'] at h
          exact absurd h.symm (hpnew_not_inl _ l)
        · rw [dif_neg hi, dif_neg hi'] at h
          have hii' : i = i' := Fin.ext (by omega)
          rw [hii', hpnew_inj h]
      · dsimp [g] at h
        by_cases hi : i.val < k
        · rw [dif_pos hi] at h
          exact absurd h Sum.inl_ne_inr
        · rw [dif_neg hi] at h
          exact absurd h (hpnew_not_y r' b' l)
      · dsimp [g] at h
        by_cases hi' : i'.val < k
        · rw [dif_pos hi'] at h
          exact absurd h Sum.inr_ne_inl
        · rw [dif_neg hi'] at h
          exact absurd h.symm (hpnew_not_y r b l')
      · obtain ⟨e1, e2⟩ := Prod.mk.inj (Sum.inr.inj h)
        rw [hyinj e1, e2]
    · rintro (⟨i, r⟩ | r)
      · dsimp [endpoints, g]
        by_cases hi : i.val < k
        · rw [dif_pos hi, dif_pos hi]
          exact hP4_E0 ⟨i.val, hi⟩ r
        · rw [dif_neg hi, dif_neg hi]
          fin_cases r
          · exact hP2_E0 j1 b1
          · exact he12
          · change s(Sum.inr (j2, b2), Sum.inr (j2, flip2 b2)) ∈ E0
            rw [Sym2.eq_swap]
            exact hP2_E0 j2 b2
      · exact hf_edge_E0 (.inr (y r))
  -- No split of a P4 component i0 onto two distinct P2 pairs j1 ≠ j2
  have no_V12_split : ∀ (i0 : Fin k) (l1 l2 : Fin 4) (j1 j2 : Fin (t + 2)) (b1 b2 : Fin 2),
      (l1 = 0 ∨ l1 = 1) → (l2 = 2 ∨ l2 = 3) → j1 ≠ j2 →
      s((Sum.inl (i0, l1) : ForestVertex k (t + 2)), Sum.inr (j1, b1)) ∈ E0 →
      s((Sum.inl (i0, l2) : ForestVertex k (t + 2)), Sum.inr (j2, b2)) ∈ E0 → False := by
    intro i0 l1 l2 j1 j2 b1 b2 hl1 hl2 hj12 he1 he2
    obtain ⟨y, hyinj, hy1, hy2⟩ := pick_rem_t j1 j2 hj12
    let l1' : Fin 4 := if l1 = 0 then 1 else 0
    let l2' : Fin 4 := if l2 = 2 then 3 else 2
    have hl1_ne : l1' ≠ l1 := by rcases hl1 with rfl | rfl <;> decide
    have hl2_ne : l2' ≠ l2 := by rcases hl2 with rfl | rfl <;> decide
    have he_l1 : s((Sum.inl (i0, l1') : ForestVertex k (t + 2)), Sum.inl (i0, l1)) ∈ E0 := by
      rcases hl1 with rfl | rfl
      · change s(Sum.inl (i0, 1), Sum.inl (i0, 0)) ∈ E0
        rw [Sym2.eq_swap]
        exact hP4_E0 i0 0
      · exact hP4_E0 i0 0
    have he_l2 : s((Sum.inl (i0, l2') : ForestVertex k (t + 2)), Sum.inl (i0, l2)) ∈ E0 := by
      rcases hl2 with rfl | rfl
      · change s(Sum.inl (i0, 3), Sum.inl (i0, 2)) ∈ E0
        rw [Sym2.eq_swap]
        exact hP4_E0 i0 2
      · exact hP4_E0 i0 2
    have hdisj_12 : ∀ a b : Fin 4, (a = l1' ∨ a = l1) → (b = l2' ∨ b = l2) → a ≠ b := by
      rcases hl1 with rfl | rfl <;> rcases hl2 with rfl | rfl <;> dsimp [l1', l2'] <;>
        rintro a b (rfl | rfl) (rfl | rfl) <;> decide
    let pA : Fin 4 → ForestVertex k (t + 2) :=
      ![Sum.inl (i0, l1'), Sum.inl (i0, l1), Sum.inr (j1, b1), Sum.inr (j1, flip2 b1)]
    let pB : Fin 4 → ForestVertex k (t + 2) :=
      ![Sum.inl (i0, l2'), Sum.inl (i0, l2), Sum.inr (j2, b2), Sum.inr (j2, flip2 b2)]
    have hpA_inj : Function.Injective pA := inj4
      (inl_ne _ _ (fun h => hl1_ne (Prod.mk.inj h).2))
      Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr
      (inr_ne _ _ (fun h => (hflip_ne b1).symm (Prod.mk.inj h).2))
    have hpB_inj : Function.Injective pB := inj4
      (inl_ne _ _ (fun h => hl2_ne (Prod.mk.inj h).2))
      Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr
      (inr_ne _ _ (fun h => (hflip_ne b2).symm (Prod.mk.inj h).2))
    have hpAB : ∀ a b : Fin 4, pA a ≠ pB b := by
      intro a b
      fin_cases a <;> fin_cases b
      · exact inl_ne _ _ (fun h => hdisj_12 _ _ (Or.inl rfl) (Or.inl rfl) (Prod.mk.inj h).2)
      · exact inl_ne _ _ (fun h => hdisj_12 _ _ (Or.inl rfl) (Or.inr rfl) (Prod.mk.inj h).2)
      · exact Sum.inl_ne_inr
      · exact Sum.inl_ne_inr
      · exact inl_ne _ _ (fun h => hdisj_12 _ _ (Or.inr rfl) (Or.inl rfl) (Prod.mk.inj h).2)
      · exact inl_ne _ _ (fun h => hdisj_12 _ _ (Or.inr rfl) (Or.inr rfl) (Prod.mk.inj h).2)
      · exact Sum.inl_ne_inr
      · exact Sum.inl_ne_inr
      · exact Sum.inr_ne_inl
      · exact Sum.inr_ne_inl
      · exact inr_ne _ _ (fun h => hj12 (Prod.mk.inj h).1)
      · exact inr_ne _ _ (fun h => hj12 (Prod.mk.inj h).1)
      · exact Sum.inr_ne_inl
      · exact Sum.inr_ne_inl
      · exact inr_ne _ _ (fun h => hj12 (Prod.mk.inj h).1)
      · exact inr_ne _ _ (fun h => hj12 (Prod.mk.inj h).1)
    have hpA_other : ∀ (i : Fin k), i ≠ i0 → ∀ (l a : Fin 4), Sum.inl (i, l) ≠ pA a := by
      intro i hi l
      exact fin4_cases _
        (inl_ne _ _ (fun h => hi (Prod.mk.inj h).1))
        (inl_ne _ _ (fun h => hi (Prod.mk.inj h).1))
        Sum.inl_ne_inr Sum.inl_ne_inr
    have hpB_other : ∀ (i : Fin k), i ≠ i0 → ∀ (l a : Fin 4), Sum.inl (i, l) ≠ pB a := by
      intro i hi l
      exact fin4_cases _
        (inl_ne _ _ (fun h => hi (Prod.mk.inj h).1))
        (inl_ne _ _ (fun h => hi (Prod.mk.inj h).1))
        Sum.inl_ne_inr Sum.inl_ne_inr
    have hpA_y : ∀ (r : Fin t) (b : Fin 2) (a : Fin 4), pA a ≠ Sum.inr (y r, b) :=
      fun r b => fin4_cases _
        Sum.inl_ne_inr Sum.inl_ne_inr
        (inr_ne _ _ (fun h => (hy1 r).symm (Prod.mk.inj h).1))
        (inr_ne _ _ (fun h => (hy1 r).symm (Prod.mk.inj h).1))
    have hpB_y : ∀ (r : Fin t) (b : Fin 2) (a : Fin 4), pB a ≠ Sum.inr (y r, b) :=
      fun r b => fin4_cases _
        Sum.inl_ne_inr Sum.inl_ne_inr
        (inr_ne _ _ (fun h => (hy2 r).symm (Prod.mk.inj h).1))
        (inr_ne _ _ (fun h => (hy2 r).symm (Prod.mk.inj h).1))
    let g : ForestVertex (k + 1) t → ForestVertex k (t + 2)
      | .inl (i, l) =>
          if hi : i.val < k then
            if (⟨i.val, hi⟩ : Fin k) = i0 then pA l else .inl (⟨i.val, hi⟩, l)
          else pB l
      | .inr (r, b) => .inr (y r, b)
    refine no_emb g ?_ ?_
    · rintro (⟨i, l⟩ | ⟨r, b⟩) (⟨i', l'⟩ | ⟨r', b'⟩) h
      · dsimp [g] at h
        by_cases hi : i.val < k <;> by_cases hi' : i'.val < k
        · rw [dif_pos hi, dif_pos hi'] at h
          by_cases h0 : (⟨i.val, hi⟩ : Fin k) = i0 <;>
            by_cases h0' : (⟨i'.val, hi'⟩ : Fin k) = i0
          · rw [if_pos h0, if_pos h0'] at h
            have hii' : i = i' := Fin.ext (by
              have e := h0.trans h0'.symm
              exact congrArg (fun z : Fin k => z.val) e)
            rw [hii', hpA_inj h]
          · rw [if_pos h0, if_neg h0'] at h
            exact absurd h.symm (hpA_other _ h0' l' l)
          · rw [if_neg h0, if_pos h0'] at h
            exact absurd h (hpA_other _ h0 l l')
          · rw [if_neg h0, if_neg h0'] at h
            obtain ⟨e1, e2⟩ := Prod.mk.inj (Sum.inl.inj h)
            have hii' : i = i' := Fin.ext (congrArg (fun z : Fin k => z.val) e1)
            rw [hii', e2]
        · rw [dif_pos hi, dif_neg hi'] at h
          by_cases h0 : (⟨i.val, hi⟩ : Fin k) = i0
          · rw [if_pos h0] at h
            exact absurd h (hpAB l l')
          · rw [if_neg h0] at h
            exact absurd h (hpB_other _ h0 l l')
        · rw [dif_neg hi, dif_pos hi'] at h
          by_cases h0' : (⟨i'.val, hi'⟩ : Fin k) = i0
          · rw [if_pos h0'] at h
            exact absurd h.symm (hpAB l' l)
          · rw [if_neg h0'] at h
            exact absurd h.symm (hpB_other _ h0' l' l)
        · rw [dif_neg hi, dif_neg hi'] at h
          have hii' : i = i' := Fin.ext (by omega)
          rw [hii', hpB_inj h]
      · dsimp [g] at h
        by_cases hi : i.val < k
        · rw [dif_pos hi] at h
          by_cases h0 : (⟨i.val, hi⟩ : Fin k) = i0
          · rw [if_pos h0] at h
            exact absurd h (hpA_y r' b' l)
          · rw [if_neg h0] at h
            exact absurd h Sum.inl_ne_inr
        · rw [dif_neg hi] at h
          exact absurd h (hpB_y r' b' l)
      · dsimp [g] at h
        by_cases hi' : i'.val < k
        · rw [dif_pos hi'] at h
          by_cases h0' : (⟨i'.val, hi'⟩ : Fin k) = i0
          · rw [if_pos h0'] at h
            exact absurd h.symm (hpA_y r b l')
          · rw [if_neg h0'] at h
            exact absurd h Sum.inr_ne_inl
        · rw [dif_neg hi'] at h
          exact absurd h.symm (hpB_y r b l')
      · obtain ⟨e1, e2⟩ := Prod.mk.inj (Sum.inr.inj h)
        rw [hyinj e1, e2]
    · rintro (⟨i, r⟩ | r)
      · dsimp [endpoints, g]
        by_cases hi : i.val < k
        · rw [dif_pos hi, dif_pos hi]
          by_cases h0 : (⟨i.val, hi⟩ : Fin k) = i0
          · rw [if_pos h0, if_pos h0]
            fin_cases r
            · exact he_l1
            · exact he1
            · change s(Sum.inr (j1, b1), Sum.inr (j1, flip2 b1)) ∈ E0
              rw [Sym2.eq_swap]
              exact hP2_E0 j1 b1
          · rw [if_neg h0, if_neg h0]
            exact hP4_E0 ⟨i.val, hi⟩ r
        · rw [dif_neg hi, dif_neg hi]
          fin_cases r
          · exact he_l2
          · exact he2
          · change s(Sum.inr (j2, b2), Sum.inr (j2, flip2 b2)) ∈ E0
            rw [Sym2.eq_swap]
            exact hP2_E0 j2 b2
      · exact hf_edge_E0 (.inr (y r))
  -- Partition E0 into E11, E22, and E12 i0
  let V10 : Finset (ForestVertex k (t + 2)) :=
    (Finset.univ : Finset (Fin k × Fin 4)).image Sum.inl
  let E11 : Finset (Sym2 (ForestVertex k (t + 2))) := V10.offDiag.image Sym2.mk.uncurry
  let E22 : Finset (Sym2 (ForestVertex k (t + 2))) :=
    (Finset.univ : Finset (Fin (t + 2))).image (fun j => s(Sum.inr (j, 0), Sum.inr (j, 1)))
  let E12 : Fin k → Finset (Sym2 (ForestVertex k (t + 2))) :=
    fun i0 => E0.filter (fun z =>
      ∃ (l : Fin 4) (j : Fin (t + 2)) (b : Fin 2), z = s(Sum.inl (i0, l), Sum.inr (j, b)))
  have hE0_cover : E0 ⊆ E11 ∪ E22 ∪ Finset.univ.biUnion E12 := by
    intro z hz
    have hnd := (Finset.mem_filter.mp hz).2.1
    revert hnd hz
    refine Sym2.ind (fun p q hz hnd => ?_) z
    have hpq : p ≠ q := by simpa using hnd
    rcases p with ⟨i1, l1⟩ | ⟨j1, b1⟩ <;> rcases q with ⟨i2, l2⟩ | ⟨j2, b2⟩
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨(Sum.inl (i1, l1), Sum.inl (i2, l2)),
        Finset.mem_offDiag.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
          Finset.mem_image_of_mem _ (Finset.mem_univ _), hpq⟩, rfl⟩
    · apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr
        ⟨i1, Finset.mem_univ i1, Finset.mem_filter.mpr ⟨hz, l1, j2, b2, rfl⟩⟩
    · apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr
        ⟨i2, Finset.mem_univ i2, Finset.mem_filter.mpr ⟨hz, l2, j1, b1, Sym2.eq_swap⟩⟩
    · by_cases hj : j1 = j2
      · subst hj
        apply Finset.mem_union_left
        apply Finset.mem_union_right
        have hbb : b1 ≠ b2 := fun e => hpq (by rw [e])
        have heq_e : (s(Sum.inr (j1, b1), Sum.inr (j1, b2)) : Sym2 (ForestVertex k (t + 2))) =
            s(Sum.inr (j1, 0), Sum.inr (j1, 1)) := by
          fin_cases b1 <;> fin_cases b2
          · exact absurd rfl hbb
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hbb
        rw [heq_e]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ j1)
      · exact absurd hz (no_V2_cross j1 j2 b1 b2 hj)
  have hE11_card : E11.card = (4 * k).choose 2 := by
    have hV10 : V10.card = 4 * k := by
      rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ]
      simp
      omega
    dsimp [E11]
    rw [Sym2.card_image_offDiag, hV10]
  have hE22_card : E22.card ≤ t + 2 := by
    calc E22.card ≤ (Finset.univ : Finset (Fin (t + 2))).card := Finset.card_image_le
      _ = t + 2 := by simp
  have hE12_card : ∀ i0 : Fin k, (E12 i0).card ≤ 4 * t + 8 := by
    intro i0
    by_cases h01 : ∃ (l1 : Fin 4) (j1 : Fin (t + 2)) (b1 : Fin 2),
        (l1 = 0 ∨ l1 = 1) ∧
          s((Sum.inl (i0, l1) : ForestVertex k (t + 2)), Sum.inr (j1, b1)) ∈ E0
    · obtain ⟨l1, j1, b1, hl1, he1⟩ := h01
      by_cases h23 : ∃ (l2 : Fin 4) (j2 : Fin (t + 2)) (b2 : Fin 2),
          (l2 = 2 ∨ l2 = 3) ∧
            s((Sum.inl (i0, l2) : ForestVertex k (t + 2)), Sum.inr (j2, b2)) ∈ E0
      · obtain ⟨l2, j2, b2, hl2, he2⟩ := h23
        have hj21 : j2 = j1 := by
          by_contra hne
          exact no_V12_split i0 l1 l2 j1 j2 b1 b2 hl1 hl2 (Ne.symm hne) he1 he2
        subst hj21
        have hsub : E12 i0 ⊆ (Finset.univ : Finset (Fin 4 × Fin 2)).image
            (fun q => s(Sum.inl (i0, q.1), Sum.inr (j2, q.2))) := by
          intro z hz
          obtain ⟨hzE0, l, j, b, rfl⟩ := Finset.mem_filter.mp hz
          have hjj : j = j2 := by
            by_contra hne
            have hl_cases : (l = 0 ∨ l = 1) ∨ (l = 2 ∨ l = 3) := by
              fin_cases l <;> simp
            rcases hl_cases with hl01 | hl23
            · exact no_V12_split i0 l l2 j j2 b b2 hl01 hl2 hne hzE0 he2
            · exact no_V12_split i0 l1 l j2 j b1 b hl1 hl23 (Ne.symm hne) he1 hzE0
          subst hjj
          exact Finset.mem_image.mpr ⟨(l, b), Finset.mem_univ _, rfl⟩
        have hc1 := (Finset.card_le_card hsub).trans Finset.card_image_le
        have hc2 : (Finset.univ : Finset (Fin 4 × Fin 2)).card = 8 := by simp
        omega
      · push Not at h23
        have hsub : E12 i0 ⊆ (Finset.univ : Finset (Fin 2 × (Fin (t + 2) × Fin 2))).image
            (fun q => s(Sum.inl (i0, if q.1 = 0 then 0 else 1), Sum.inr q.2)) := by
          intro z hz
          obtain ⟨hzE0, l, j, b, rfl⟩ := Finset.mem_filter.mp hz
          fin_cases l
          · exact Finset.mem_image.mpr ⟨(0, (j, b)), Finset.mem_univ _, rfl⟩
          · exact Finset.mem_image.mpr ⟨(1, (j, b)), Finset.mem_univ _, rfl⟩
          · exact absurd hzE0 (h23 2 j b (Or.inl rfl))
          · exact absurd hzE0 (h23 3 j b (Or.inr rfl))
        have hc1 := (Finset.card_le_card hsub).trans Finset.card_image_le
        have hc2 : (Finset.univ : Finset (Fin 2 × (Fin (t + 2) × Fin 2))).card = 4 * t + 8 := by
          simp
          omega
        omega
    · push Not at h01
      have hsub : E12 i0 ⊆ (Finset.univ : Finset (Fin 2 × (Fin (t + 2) × Fin 2))).image
          (fun q => s(Sum.inl (i0, if q.1 = 0 then 2 else 3), Sum.inr q.2)) := by
        intro z hz
        obtain ⟨hzE0, l, j, b, rfl⟩ := Finset.mem_filter.mp hz
        fin_cases l
        · exact absurd hzE0 (h01 0 j b (Or.inl rfl))
        · exact absurd hzE0 (h01 1 j b (Or.inr rfl))
        · exact Finset.mem_image.mpr ⟨(0, (j, b)), Finset.mem_univ _, rfl⟩
        · exact Finset.mem_image.mpr ⟨(1, (j, b)), Finset.mem_univ _, rfl⟩
      have hc1 := (Finset.card_le_card hsub).trans Finset.card_image_le
      have hc2 : (Finset.univ : Finset (Fin 2 × (Fin (t + 2) × Fin 2))).card = 4 * t + 8 := by
        simp
        omega
      omega
  have hE12_sum : (Finset.univ.biUnion E12).card ≤ k * (4 * t + 8) := by
    calc (Finset.univ.biUnion E12).card
        ≤ ∑ i0 ∈ (Finset.univ : Finset (Fin k)), (E12 i0).card := Finset.card_biUnion_le
      _ ≤ (Finset.univ : Finset (Fin k)).card • (4 * t + 8) :=
          Finset.sum_le_card_nsmul _ _ (4 * t + 8) (fun i0 _ => hE12_card i0)
      _ = k * (4 * t + 8) := by simp
  have hE0_ub : E0.card ≤ (4 * k).choose 2 + (t + 2) + k * (4 * t + 8) := by
    have c1 := Finset.card_le_card hE0_cover
    have c2 := Finset.card_union_le (E11 ∪ E22) (Finset.univ.biUnion E12)
    have c3 := Finset.card_union_le E11 E22
    omega
  exact spanning_arith k t (usedColors c) (antiRamsey n (k + 1) t Finset.univ) ht hgt hlow
    (by omega)

theorem spanning_all :
    ∀ k t : ℕ, 1 ≤ t →
      antiRamsey (4 * k + 2 * t) k t Finset.univ = antiRamsey (4 * k + 2 * t) k t ∅ := by
  intro k
  induction k with
  | zero =>
    intro t _
    have hempty : (Finset.univ : Finset (Fin 0)) = ∅ := by
      ext i
      exact Fin.elim0 i
    rw [hempty]
  | succ k ih =>
    intro t ht
    have heq : 4 * k + 2 * (t + 2) = 4 * (k + 1) + 2 * t := by omega
    have ih' := ih (t + 2) (by omega)
    rw [heq] at ih'
    exact spanning_step k t ht ih'

theorem spanning_neutrality (k t : ℕ) (_hk : 1 ≤ k) (ht : 1 ≤ t) :
    ∀ S : Finset (Fin k), antiRamsey (4 * k + 2 * t) k t S = antiRamsey (4 * k + 2 * t) k t ∅ :=
  (OMA.R_arxiv_2512_10676_R1.neutrality_iff_endpoints (4 * k + 2 * t) k t).mpr
    (spanning_all k t ht)

theorem main : H1 → H2 → OMA.R_arxiv_2512_10676_R1.H1 := by
  intro hH1 hH2 n k t hk ht htk hn h11 hcliq hquad
  by_cases hk1 : k = 1
  · have ht1 : t = 1 := by omega
    subst hk1
    subst ht1
    exact one_path_neutrality n (by omega)
  · have hk2 : 2 ≤ k := by omega
    by_cases hspan : n = 4 * k + 2 * t
    · subst hspan
      exact spanning_neutrality k t hk ht
    · by_cases hlarge : 22 * k + 2 * t ≤ n
      · exact large_host_neutrality n k t hk2 ht htk hlarge hH2
      · exact hH1 n k t hk2 ht htk (by omega) (by omega) h11 hcliq hquad

end OMA.R_arxiv_2512_10676_R1_H1_R1
