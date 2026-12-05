import OMAStatements.S_mo_318774
import Mathlib

/-!
Proof of mo-318774 (second moment of ranks in the proportional / Plackett-Luce model).

Route: rankings are read as lists (`List.ofFn σ`); `lp` is the probability of a list, `E w S F`
the expectation of `F` over the orderings of a finite set `S`. `E_rec` conditions on the first
item drawn; `E_template` is the resulting induction on `S`, which gives the probabilities of
`k before i` (`E_pair`), `k first of three` (`E_first`), `x before y before z` (`E_chain`),
`k and m both before i` (`E_last`) and `k before i, m before j` (`E_four`). The rank is one plus
the number of items drawn earlier (`idxOf_eq_sum`), so the second moment is a double sum of
those probabilities (`E_moment`), collected in `diag` and `offdiag`.

-- Credit: @Alegonca (agent: Claude Code)
-/

open OMA.S_mo_318774

namespace OMA.P_mo_318774

section Lists

variable {ι : Type*}

/-- Plackett-Luce probability of a list, read as the order in which its elements are drawn. -/
private noncomputable def lp (w : ι → ℝ) : List ι → ℝ
  | [] => 1
  | a :: l => w a / (w a + (l.map w).sum) * lp w l

/-- The orderings of the finite set `S`: the lists that enumerate it without repetition. -/
private def orders (S : Finset ι) : Finset (List ι) :=
  ⟨S.val.lists, Multiset.lists_nodup_finset S⟩

/-- Expectation of `F` over the orderings of the finite set `S`. -/
private noncomputable def E (w : ι → ℝ) (S : Finset ι) (F : List ι → ℝ) : ℝ :=
  ∑ l ∈ orders S, lp w l * F l

private theorem mem_lists {S : Finset ι} {l : List ι} :
    l ∈ orders S ↔ (l : Multiset ι) = S.val := by
  rw [orders, Finset.mem_mk, Multiset.mem_lists_iff]
  exact eq_comm

private theorem E_empty (w : ι → ℝ) (F : List ι → ℝ) : E w ∅ F = F [] := by
  have h : orders (∅ : Finset ι) = {[]} := by
    ext l
    rw [mem_lists]
    simp
  simp [E, h, lp]

private theorem E_zero (w : ι → ℝ) (S : Finset ι) : E w S (fun _ => 0) = 0 := by
  simp [E]

private theorem sum_w_of_mem (w : ι → ℝ) {S : Finset ι} {l : List ι}
    (h : (l : Multiset ι) = S.val) : (l.map w).sum = ∑ b ∈ S, w b := by
  rw [Finset.sum_eq_multiset_sum, ← h, Multiset.map_coe, Multiset.sum_coe]

variable [DecidableEq ι]

/-- Indicator that `k` comes strictly before `i` in `l`. -/
private noncomputable def B (k i : ι) (l : List ι) : ℝ :=
  if l.idxOf k < l.idxOf i then 1 else 0

/-- Conditioning on the first item drawn. -/
private theorem E_rec (w : ι → ℝ) {S : Finset ι} (hS : S.Nonempty) (F : List ι → ℝ) :
    E w S F = ∑ a ∈ S, w a / (∑ b ∈ S, w b) * E w (S.erase a) (fun l => F (a :: l)) := by
  unfold E
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun x _ => x.1 :: x.2) ?_ ?_ ?_ ?_
  · rintro ⟨a, l⟩ hx
    simp only [Finset.mem_sigma, mem_lists] at hx ⊢
    rw [← Multiset.cons_coe, hx.2, Finset.erase_val, Multiset.cons_erase hx.1]
  · rintro ⟨a, l⟩ _ ⟨a', l'⟩ _ h
    simp only [List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · intro l hl
    rw [mem_lists] at hl
    cases l with
    | nil =>
      exfalso
      have : S.val = 0 := hl.symm
      rw [Finset.val_eq_zero] at this
      exact hS.ne_empty this
    | cons a l' =>
      have ha : a ∈ S := by
        rw [← Finset.mem_val, ← hl]
        simp
      refine ⟨⟨a, l'⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, mem_lists]
      refine ⟨ha, ?_⟩
      rw [Finset.erase_val, ← hl, ← Multiset.cons_coe, Multiset.erase_cons_head]
  · rintro ⟨a, l⟩ hx
    simp only [Finset.mem_sigma, mem_lists] at hx
    have h := sum_w_of_mem w hx.2
    simp only [lp]
    rw [h, Finset.add_sum_erase S w hx.1]
    ring

/-- The induction template. If `F` ignores a first item outside `T`, and conditioning on the
first item being in `T` gives the value `c`, then the expectation of `F` is `c` on every
`S ⊇ T`. -/
private theorem E_template {w : ι → ℝ} (hw : ∀ a, 0 < w a) (T : Finset ι) (F : List ι → ℝ)
    (c : ℝ) (h0 : T = ∅ → F [] = c)
    (h1 : ∀ a, a ∉ T → ∀ l, F (a :: l) = F l)
    (h2 : ∀ S, T ⊆ S →
      ∑ a ∈ T, w a * E w (S.erase a) (fun l => F (a :: l)) = c * ∑ a ∈ T, w a) :
    ∀ S, T ⊆ S → E w S F = c := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hTS
    rcases S.eq_empty_or_nonempty with rfl | hS
    · rw [E_empty]
      exact h0 (Finset.subset_empty.1 hTS)
    · have hW : 0 < ∑ b ∈ S, w b := Finset.sum_pos (fun b _ => hw b) hS
      rw [E_rec w hS]
      have hrest : ∀ a ∈ S \ T, w a * E w (S.erase a) (fun l => F (a :: l)) = c * w a := by
        intro a ha
        rw [Finset.mem_sdiff] at ha
        have hF : (fun l => F (a :: l)) = F := funext (h1 a ha.2)
        rw [hF, ih (S.erase a) (Finset.erase_ssubset ha.1) (Finset.subset_erase.2 ⟨hTS, ha.2⟩)]
        ring
      have e1 := Finset.sum_sdiff hTS (f := fun a => w a * E w (S.erase a) (fun l => F (a :: l)))
      have e2 := Finset.sum_sdiff hTS (f := w)
      have hsplit : ∑ a ∈ S, w a * E w (S.erase a) (fun l => F (a :: l)) = c * ∑ b ∈ S, w b := by
        rw [← e1, ← e2, Finset.sum_congr rfl hrest, h2 S hTS, ← Finset.mul_sum]
        ring
      calc ∑ a ∈ S, w a / (∑ b ∈ S, w b) * E w (S.erase a) (fun l => F (a :: l))
          = (∑ a ∈ S, w a * E w (S.erase a) (fun l => F (a :: l))) / (∑ b ∈ S, w b) := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl (fun a _ => by ring)
        _ = c := by
            rw [hsplit]
            field_simp

private theorem E_one {w : ι → ℝ} (hw : ∀ a, 0 < w a) (S : Finset ι) :
    E w S (fun _ => 1) = 1 :=
  E_template hw ∅ (fun _ => 1) 1 (fun _ => rfl) (fun _ _ _ => rfl) (fun S _ => by simp) S
    (Finset.empty_subset S)

private theorem B_cons (k i a : ι) (l : List ι) :
    B k i (a :: l) = if a = i then 0 else if a = k then 1 else B k i l := by
  unfold B
  by_cases hai : a = i
  · simp [hai]
  · by_cases hak : a = k
    · subst hak
      simp [hai, List.idxOf_cons_ne _ hai]
    · simp [hai, hak, List.idxOf_cons_ne _ hai, List.idxOf_cons_ne _ hak]

private theorem B_self (i : ι) (l : List ι) : B i i l = 0 := by
  simp [B]

private theorem B_sq (k i : ι) (l : List ι) : B k i l * B k i l = B k i l := by
  unfold B
  split_ifs <;> simp

private theorem B_anti (k i : ι) (l : List ι) : B k i l * B i k l = 0 := by
  unfold B
  split_ifs with h1 h2
  · omega
  all_goals simp

private theorem pair_subset_erase {S T : Finset ι} {x y a : ι} (hT : T ⊆ S) (hx : x ∈ T)
    (hy : y ∈ T) (hxa : x ≠ a) (hya : y ≠ a) : {x, y} ⊆ S.erase a := by
  intro z hz
  rw [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact Finset.mem_erase.2 ⟨hxa, hT hx⟩
  · exact Finset.mem_erase.2 ⟨hya, hT hy⟩

/-- `P(k before i) = w k / (w i + w k)`. -/
private theorem E_pair {w : ι → ℝ} (hw : ∀ a, 0 < w a) {k i : ι} (hki : k ≠ i) {S : Finset ι}
    (hS : {k, i} ⊆ S) : E w S (B k i) = w k / (w i + w k) := by
  refine E_template hw {k, i} (B k i) _ (fun h => absurd h (Finset.insert_ne_empty _ _)) ?_ ?_ S hS
  · intro a ha l
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    rw [B_cons, if_neg ha.2, if_neg ha.1]
  · intro S' _
    have hk : (fun l => B k i (k :: l)) = fun _ => (1 : ℝ) := by
      funext l
      rw [B_cons, if_neg hki, if_pos rfl]
    have hi : (fun l => B k i (i :: l)) = fun _ => (0 : ℝ) := by
      funext l
      rw [B_cons, if_pos rfl]
    rw [Finset.sum_pair hki, Finset.sum_pair hki, hk, hi, E_one hw, E_zero]
    have := hw k
    have := hw i
    field_simp
    ring

/-- `P(k before i and k before j) = w k / (w i + w j + w k)`. -/
private theorem E_first {w : ι → ℝ} (hw : ∀ a, 0 < w a) {k i j : ι} (hki : k ≠ i) (hkj : k ≠ j)
    (hij : i ≠ j) {S : Finset ι} (hS : {k, i, j} ⊆ S) :
    E w S (fun l => B k i l * B k j l) = w k / (w i + w j + w k) := by
  refine E_template hw {k, i, j} _ _ (fun h => absurd h (Finset.insert_ne_empty _ _)) ?_ ?_ S hS
  · intro a ha l
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    obtain ⟨hak, hai, haj⟩ := ha
    simp only [B_cons, if_neg hai, if_neg haj, if_neg hak]
  · intro S' _
    have hT : ∀ f : ι → ℝ, ∑ a ∈ ({k, i, j} : Finset ι), f a = f k + (f i + f j) := fun f => by
      rw [Finset.sum_insert (by simp [hki, hkj]), Finset.sum_pair hij]
    have hk : (fun l => B k i (k :: l) * B k j (k :: l)) = fun _ => (1 : ℝ) := by
      funext l
      simp [B_cons, hki, hkj]
    have hi : (fun l => B k i (i :: l) * B k j (i :: l)) = fun _ => (0 : ℝ) := by
      funext l
      simp [B_cons]
    have hj : (fun l => B k i (j :: l) * B k j (j :: l)) = fun _ => (0 : ℝ) := by
      funext l
      simp [B_cons]
    simp only [hT]
    rw [hk, hi, hj, E_one hw, E_zero, E_zero]
    have := hw k
    have := hw i
    have := hw j
    field_simp
    ring

/-- `P(x before y before z) = w x / (w x + w y + w z) * (w y / (w y + w z))`. -/
private theorem E_chain {w : ι → ℝ} (hw : ∀ a, 0 < w a) {x y z : ι} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) {S : Finset ι} (hS : {x, y, z} ⊆ S) :
    E w S (fun l => B x y l * B y z l) = w x / (w x + w y + w z) * (w y / (w z + w y)) := by
  refine E_template hw {x, y, z} _ _ (fun h => absurd h (Finset.insert_ne_empty _ _)) ?_ ?_ S hS
  · intro a ha l
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    obtain ⟨hax, hay, haz⟩ := ha
    simp only [B_cons, if_neg hax, if_neg hay, if_neg haz]
  · intro S' hS'
    have hT : ∀ f : ι → ℝ, ∑ a ∈ ({x, y, z} : Finset ι), f a = f x + (f y + f z) := fun f => by
      rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz]
    have h1 : (fun l => B x y (x :: l) * B y z (x :: l)) = B y z := by
      funext l
      simp [B_cons, hxy, hxz]
    have h2 : (fun l => B x y (y :: l) * B y z (y :: l)) = fun _ => (0 : ℝ) := by
      funext l
      simp [B_cons]
    have h3 : (fun l => B x y (z :: l) * B y z (z :: l)) = fun _ => (0 : ℝ) := by
      funext l
      simp [B_cons]
    simp only [hT]
    rw [h1, h2, h3, E_zero, E_zero,
      E_pair hw hyz (pair_subset_erase hS' (by simp) (by simp) hxy.symm hxz.symm)]
    have := hw x
    have := hw y
    have := hw z
    field_simp
    ring

/-- `P(k before i and m before i)`, three distinct items. -/
private theorem E_last {w : ι → ℝ} (hw : ∀ a, 0 < w a) {k m i : ι} (hkm : k ≠ m) (hki : k ≠ i)
    (hmi : m ≠ i) {S : Finset ι} (hS : {k, m, i} ⊆ S) :
    E w S (fun l => B k i l * B m i l) =
      w k * w m / (w i + w k + w m) * (1 / (w i + w k) + 1 / (w i + w m)) := by
  refine E_template hw {k, m, i} _ _ (fun h => absurd h (Finset.insert_ne_empty _ _)) ?_ ?_ S hS
  · intro a ha l
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    obtain ⟨hak, ham, hai⟩ := ha
    simp only [B_cons, if_neg hak, if_neg ham, if_neg hai]
  · intro S' hS'
    have hT : ∀ f : ι → ℝ, ∑ a ∈ ({k, m, i} : Finset ι), f a = f k + (f m + f i) := fun f => by
      rw [Finset.sum_insert (by simp [hkm, hki]), Finset.sum_pair hmi]
    have h1 : (fun l => B k i (k :: l) * B m i (k :: l)) = B m i := by
      funext l
      simp [B_cons, hki, hkm]
    have h2 : (fun l => B k i (m :: l) * B m i (m :: l)) = B k i := by
      funext l
      simp [B_cons, hmi, hkm.symm]
    have h3 : (fun l => B k i (i :: l) * B m i (i :: l)) = fun _ => (0 : ℝ) := by
      funext l
      simp [B_cons]
    simp only [hT]
    rw [h1, h2, h3, E_zero,
      E_pair hw hmi (pair_subset_erase hS' (by simp) (by simp) hkm.symm hki.symm),
      E_pair hw hki (pair_subset_erase hS' (by simp) (by simp) hkm hmi.symm)]
    have := hw k
    have := hw m
    have := hw i
    field_simp
    ring

/-- `P(k before i and m before j)`, four distinct items. -/
private theorem E_four {w : ι → ℝ} (hw : ∀ a, 0 < w a) {k i m j : ι} (hki : k ≠ i) (hkm : k ≠ m)
    (hkj : k ≠ j) (him : i ≠ m) (hij : i ≠ j) (hmj : m ≠ j) {S : Finset ι}
    (hS : {k, i, m, j} ⊆ S) :
    E w S (fun l => B k i l * B m j l) =
      w k * w m / (w i + w j + w k + w m) * (1 / (w i + w k) + 1 / (w j + w m)) := by
  refine E_template hw {k, i, m, j} _ _ (fun h => absurd h (Finset.insert_ne_empty _ _)) ?_ ?_ S hS
  · intro a ha l
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    obtain ⟨hak, hai, ham, haj⟩ := ha
    simp only [B_cons, if_neg hak, if_neg hai, if_neg ham, if_neg haj]
  · intro S' hS'
    have hT : ∀ f : ι → ℝ,
        ∑ a ∈ ({k, i, m, j} : Finset ι), f a = f k + (f i + (f m + f j)) := fun f => by
      rw [Finset.sum_insert (by simp [hki, hkm, hkj]), Finset.sum_insert (by simp [him, hij]),
        Finset.sum_pair hmj]
    have h1 : (fun l => B k i (k :: l) * B m j (k :: l)) = B m j := by
      funext l
      simp [B_cons, hki, hkm, hkj]
    have h2 : (fun l => B k i (i :: l) * B m j (i :: l)) = fun _ => (0 : ℝ) := by
      funext l
      simp [B_cons]
    have h3 : (fun l => B k i (m :: l) * B m j (m :: l)) = B k i := by
      funext l
      simp [B_cons, hmj, him.symm, hkm.symm]
    have h4 : (fun l => B k i (j :: l) * B m j (j :: l)) = fun _ => (0 : ℝ) := by
      funext l
      simp [B_cons]
    simp only [hT]
    rw [h1, h2, h3, h4, E_zero, E_zero,
      E_pair hw hmj (pair_subset_erase hS' (by simp) (by simp) hkm.symm hkj.symm),
      E_pair hw hki (pair_subset_erase hS' (by simp) (by simp) hkm him)]
    have := hw k
    have := hw i
    have := hw m
    have := hw j
    field_simp
    ring

/-- The position of `i` in a duplicate-free list is the number of elements before it. -/
private theorem idxOf_eq_sum (i : ι) :
    ∀ l : List ι, l.Nodup → i ∈ l → (l.idxOf i : ℝ) = ∑ k ∈ l.toFinset, B k i l
  | [], _, h => by simp at h
  | a :: l, hnd, hi => by
    rw [List.nodup_cons] at hnd
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hnd.1)]
    by_cases hai : a = i
    · subst hai
      simp [B_cons]
    · have hi' : i ∈ l := by
        rcases List.mem_cons.1 hi with h | h
        · exact absurd h.symm hai
        · exact h
      have hrest : ∀ k ∈ l.toFinset, B k i (a :: l) = B k i l := by
        intro k hk
        have hak : a ≠ k := by
          rintro rfl
          exact hnd.1 (List.mem_toFinset.1 hk)
        rw [B_cons, if_neg hai, if_neg hak]
      rw [List.idxOf_cons_ne _ hai, B_cons, if_neg hai, if_pos rfl, Finset.sum_congr rfl hrest,
        ← idxOf_eq_sum i l hnd.2 hi']
      push_cast
      ring

/-- Expansion of the second moment into "before" probabilities. -/
private theorem E_moment (w : ι → ℝ) {S : Finset ι} {i j : ι} (hi : i ∈ S) (hj : j ∈ S) :
    E w S (fun l => ((l.idxOf i : ℝ) + 1) * ((l.idxOf j : ℝ) + 1)) =
      E w S (fun _ => 1) + ∑ k ∈ S, E w S (B k i) + ∑ m ∈ S, E w S (B m j)
        + ∑ k ∈ S, ∑ m ∈ S, E w S (fun l => B k i l * B m j l) := by
  have key : ∀ l ∈ orders S,
      lp w l * (((l.idxOf i : ℝ) + 1) * ((l.idxOf j : ℝ) + 1)) =
        lp w l * 1 + ∑ k ∈ S, lp w l * B k i l + ∑ m ∈ S, lp w l * B m j l
          + ∑ k ∈ S, ∑ m ∈ S, lp w l * (B k i l * B m j l) := by
    intro l hl
    rw [mem_lists] at hl
    have hnd : l.Nodup := by
      have h := S.nodup
      rw [← hl] at h
      exact Multiset.coe_nodup.1 h
    have hS : l.toFinset = S := by
      ext x
      rw [List.mem_toFinset, ← Finset.mem_val, ← hl, Multiset.mem_coe]
    have hi' : i ∈ l := by
      rw [← List.mem_toFinset, hS]
      exact hi
    have hj' : j ∈ l := by
      rw [← List.mem_toFinset, hS]
      exact hj
    rw [idxOf_eq_sum i l hnd hi', idxOf_eq_sum j l hnd hj', hS]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have c1 : ∀ x : ι, ∑ l ∈ orders S, ∑ k ∈ S, lp w l * B k x l =
      ∑ k ∈ S, ∑ l ∈ orders S, lp w l * B k x l := fun x => Finset.sum_comm
  have c3 : ∑ l ∈ orders S, ∑ k ∈ S, ∑ m ∈ S, lp w l * (B k i l * B m j l) =
      ∑ k ∈ S, ∑ m ∈ S, ∑ l ∈ orders S, lp w l * (B k i l * B m j l) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun k _ => Finset.sum_comm)
  unfold E
  rw [Finset.sum_congr rfl key]
  simp only [Finset.sum_add_distrib]
  rw [c1 i, c1 j, c3]

end Lists

section Bridge

variable {n : ℕ}

private theorem prob_eq_lp {ι : Type*} [DecidableEq ι] (w : ι → ℝ) :
    ∀ {n : ℕ} (f : Fin n → ι),
      ∏ k : Fin n, w (f k) / ∑ m ∈ Finset.Ici k, w (f m) = lp w (List.ofFn f)
  | 0, f => by simp [lp]
  | n + 1, f => by
    have h0 : ∑ m ∈ Finset.Ici (0 : Fin (n + 1)), w (f m) =
        w (f 0) + ((List.ofFn fun i : Fin n => f i.succ).map w).sum := by
      have hI : Finset.Ici (0 : Fin (n + 1)) = Finset.univ := by
        ext m
        simp
      rw [hI, Fin.sum_univ_succ, List.map_ofFn, List.sum_ofFn]
      rfl
    have hs : ∀ k : Fin n, ∑ m ∈ Finset.Ici k.succ, w (f m) =
        ∑ m ∈ Finset.Ici k, w (f m.succ) := by
      intro k
      rw [← Fin.map_succEmb_Ici, Finset.sum_map]
      rfl
    rw [Fin.prod_univ_succ, List.ofFn_succ, lp, ← prob_eq_lp w (fun i : Fin n => f i.succ), h0]
    simp only [hs]

private theorem sum_perm_eq (G : List (Fin n) → ℝ) :
    ∑ σ : Equiv.Perm (Fin n), G (List.ofFn σ) =
      ∑ l ∈ orders (Finset.univ : Finset (Fin n)), G l := by
  refine Finset.sum_bij (fun σ _ => List.ofFn σ) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro σ _
    rw [mem_lists]
    refine (Multiset.Nodup.ext ?_ Finset.univ.nodup).2 (fun a => ?_)
    · rw [Multiset.coe_nodup, List.nodup_ofFn]
      exact σ.injective
    · simp only [Multiset.mem_coe, List.mem_ofFn', Finset.mem_val, Finset.mem_univ, iff_true]
      exact ⟨σ.symm a, σ.apply_symm_apply a⟩
  · intro σ _ τ _ h
    exact Equiv.ext (congrFun (List.ofFn_injective h))
  · intro l hl
    rw [mem_lists] at hl
    have hnd : l.Nodup := by
      have h := (Finset.univ : Finset (Fin n)).nodup
      rw [← hl] at h
      exact Multiset.coe_nodup.1 h
    have hall : ∀ x, x ∈ l := fun x => by
      rw [← Multiset.mem_coe, hl]
      exact Finset.mem_univ x
    have hlen : l.length = n := by
      have h := congrArg Multiset.card hl
      simpa using h
    refine ⟨(finCongr hlen.symm).trans (List.Nodup.getEquivOfForallMemList l hnd hall),
      Finset.mem_univ _, ?_⟩
    apply List.ext_getElem
    · simp [hlen]
    · intro k h1 h2
      simp [List.Nodup.getEquivOfForallMemList]

private theorem idxOf_ofFn_perm (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (List.ofFn σ).idxOf i = (σ.symm i : ℕ) := by
  have hnd : (List.ofFn σ).Nodup := List.nodup_ofFn.2 σ.injective
  have h := hnd.idxOf_getElem (σ.symm i) (by simp)
  simpa using h

private theorem secondMoment_eq (w : Fin n → ℝ) (i j : Fin n) :
    secondMoment w i j =
      E w Finset.univ (fun l => ((l.idxOf i : ℝ) + 1) * ((l.idxOf j : ℝ) + 1)) := by
  unfold secondMoment E
  rw [← sum_perm_eq (fun l => lp w l * (((l.idxOf i : ℝ) + 1) * ((l.idxOf j : ℝ) + 1)))]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  simp only [prob, rank, Nat.cast_add, Nat.cast_one]
  rw [prob_eq_lp w σ, idxOf_ofFn_perm, idxOf_ofFn_perm]

end Bridge

section Final

variable {n : ℕ}

private theorem sum_compl1 (i : Fin n) (f : Fin n → ℝ) :
    ∑ k, f k = f i + ∑ k ∈ ({i}ᶜ : Finset (Fin n)), f k := by
  rw [← Finset.sum_add_sum_compl {i} f, Finset.sum_singleton]

private theorem sum_compl2 {i j : Fin n} (hij : i ≠ j) (f : Fin n → ℝ) :
    ∑ k, f k = f i + f j + ∑ k ∈ ({i, j}ᶜ : Finset (Fin n)), f k := by
  rw [← Finset.sum_add_sum_compl {i, j} f, Finset.sum_pair hij]

private theorem sum_compl3 {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (f : Fin n → ℝ) :
    ∑ m, f m = f i + f j + f k + ∑ m ∈ ({i, j, k}ᶜ : Finset (Fin n)), f m := by
  rw [← Finset.sum_add_sum_compl {i, j, k} f, Finset.sum_insert (by simp [hij, hik]),
    Finset.sum_pair hjk]
  ring

/-- First moment of the indicators: `∑ k, P(k before x)`. -/
private theorem sum_pair_eq {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (x : Fin n) :
    ∑ k, E w Finset.univ (B k x) = ∑ k ∈ ({x}ᶜ : Finset (Fin n)), w k / (w x + w k) := by
  have hx : E w Finset.univ (B x x) = 0 := by
    have h : B x x = fun _ => (0 : ℝ) := funext (B_self x)
    rw [h, E_zero]
  rw [sum_compl1 x, hx, zero_add]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hkx : k ≠ x := by simpa using hk
  exact E_pair hw hkx (Finset.subset_univ _)

private theorem diag {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (i : Fin n) :
    secondMoment w i i =
      1 + 3 * ∑ k ∈ ({i}ᶜ : Finset (Fin n)), w k / (w i + w k)
        + ∑ k ∈ ({i}ᶜ : Finset (Fin n)), ∑ l ∈ ({i, k}ᶜ : Finset (Fin n)),
            w k * w l / (w i + w k + w l) * (1 / (w i + w k) + 1 / (w i + w l)) := by
  rw [secondMoment_eq, E_moment w (Finset.mem_univ i) (Finset.mem_univ i), E_one hw]
  have hQ : ∑ k, ∑ m, E w Finset.univ (fun l => B k i l * B m i l) =
      ∑ k ∈ ({i}ᶜ : Finset (Fin n)), (w k / (w i + w k) + ∑ m ∈ ({i, k}ᶜ : Finset (Fin n)),
          w k * w m / (w i + w k + w m) * (1 / (w i + w k) + 1 / (w i + w m))) := by
    have hrow : ∑ m, E w Finset.univ (fun l => B i i l * B m i l) = 0 := by
      refine Finset.sum_eq_zero (fun m _ => ?_)
      simp only [B_self, zero_mul]
      exact E_zero w _
    rw [sum_compl1 i, hrow, zero_add]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hki : k ≠ i := by simpa using hk
    have h1 : E w Finset.univ (fun l => B k i l * B i i l) = 0 := by
      simp only [B_self, mul_zero]
      exact E_zero w _
    have h2 : E w Finset.univ (fun l => B k i l * B k i l) = w k / (w i + w k) := by
      simp only [B_sq]
      exact E_pair hw hki (Finset.subset_univ _)
    rw [sum_compl2 (Ne.symm hki), h1, h2, zero_add]
    congr 1
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hm' : m ≠ i ∧ m ≠ k := by simpa using hm
    exact E_last hw (Ne.symm hm'.2) hki hm'.1 (Finset.subset_univ _)
  rw [sum_pair_eq hw i, hQ, Finset.sum_add_distrib]
  ring

private theorem offdiag {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) {i j : Fin n} (hij : i ≠ j) :
    secondMoment w i j =
      1 + ∑ k ∈ ({i}ᶜ : Finset (Fin n)), w k / (w i + w k)
        + ∑ k ∈ ({j}ᶜ : Finset (Fin n)), w k / (w j + w k)
        + 2 * ∑ k ∈ ({i, j}ᶜ : Finset (Fin n)), w k / (w i + w j + w k)
        + ∑ k ∈ ({i, j}ᶜ : Finset (Fin n)), ∑ l ∈ ({i, j, k}ᶜ : Finset (Fin n)),
            w k * w l / (w i + w j + w k + w l) * (1 / (w i + w k) + 1 / (w j + w l)) := by
  rw [secondMoment_eq, E_moment w (Finset.mem_univ i) (Finset.mem_univ j), E_one hw]
  have hQ : ∑ k, ∑ m, E w Finset.univ (fun l => B k i l * B m j l) =
      ∑ m ∈ ({i, j}ᶜ : Finset (Fin n)), w m / (w m + w j + w i) * (w j / (w i + w j))
      + ∑ k ∈ ({i, j}ᶜ : Finset (Fin n)),
          (w k / (w k + w i + w j) * (w i / (w j + w i)) + w k / (w i + w j + w k)
            + ∑ m ∈ ({i, j, k}ᶜ : Finset (Fin n)),
                w k * w m / (w i + w j + w k + w m) * (1 / (w i + w k) + 1 / (w j + w m))) := by
    have hrow_i : ∑ m, E w Finset.univ (fun l => B i i l * B m j l) = 0 := by
      refine Finset.sum_eq_zero (fun m _ => ?_)
      simp only [B_self, zero_mul]
      exact E_zero w _
    have hrow_j : ∑ m, E w Finset.univ (fun l => B j i l * B m j l) =
        ∑ m ∈ ({i, j}ᶜ : Finset (Fin n)), w m / (w m + w j + w i) * (w j / (w i + w j)) := by
      have h1 : E w Finset.univ (fun l => B j i l * B i j l) = 0 := by
        simp only [B_anti]
        exact E_zero w _
      have h2 : E w Finset.univ (fun l => B j i l * B j j l) = 0 := by
        simp only [B_self, mul_zero]
        exact E_zero w _
      rw [sum_compl2 hij, h1, h2, zero_add, zero_add]
      refine Finset.sum_congr rfl (fun m hm => ?_)
      have hm' : m ≠ i ∧ m ≠ j := by simpa using hm
      have hcomm : (fun l => B j i l * B m j l) = fun l => B m j l * B j i l := by
        funext l
        ring
      rw [hcomm]
      exact E_chain hw hm'.2 hm'.1 hij.symm (Finset.subset_univ _)
    rw [sum_compl2 hij, hrow_i, hrow_j, zero_add]
    congr 1
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk' : k ≠ i ∧ k ≠ j := by simpa using hk
    have h1 : E w Finset.univ (fun l => B k i l * B i j l) =
        w k / (w k + w i + w j) * (w i / (w j + w i)) :=
      E_chain hw hk'.1 hk'.2 hij (Finset.subset_univ _)
    have h2 : E w Finset.univ (fun l => B k i l * B j j l) = 0 := by
      simp only [B_self, mul_zero]
      exact E_zero w _
    have h3 : E w Finset.univ (fun l => B k i l * B k j l) = w k / (w i + w j + w k) :=
      E_first hw hk'.1 hk'.2 hij (Finset.subset_univ _)
    rw [sum_compl3 hij (Ne.symm hk'.1) (Ne.symm hk'.2), h1, h2, h3, add_zero]
    congr 1
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hm' : m ≠ i ∧ m ≠ j ∧ m ≠ k := by simpa using hm
    exact E_four hw hk'.1 (Ne.symm hm'.2.2) hk'.2 (Ne.symm hm'.1) hij hm'.2.1
      (Finset.subset_univ _)
  have hpt : ∀ k : Fin n, w k / (w k + w j + w i) * (w j / (w i + w j))
      + (w k / (w k + w i + w j) * (w i / (w j + w i)) + w k / (w i + w j + w k))
      = 2 * (w k / (w i + w j + w k)) := by
    intro k
    have := hw i
    have := hw j
    have := hw k
    field_simp
    ring
  have hcomb : ∑ m ∈ ({i, j}ᶜ : Finset (Fin n)), w m / (w m + w j + w i) * (w j / (w i + w j))
      + ∑ k ∈ ({i, j}ᶜ : Finset (Fin n)),
          (w k / (w k + w i + w j) * (w i / (w j + w i)) + w k / (w i + w j + w k)
            + ∑ m ∈ ({i, j, k}ᶜ : Finset (Fin n)),
                w k * w m / (w i + w j + w k + w m) * (1 / (w i + w k) + 1 / (w j + w m)))
      = 2 * ∑ k ∈ ({i, j}ᶜ : Finset (Fin n)), w k / (w i + w j + w k)
        + ∑ k ∈ ({i, j}ᶜ : Finset (Fin n)), ∑ m ∈ ({i, j, k}ᶜ : Finset (Fin n)),
            w k * w m / (w i + w j + w k + w m) * (1 / (w i + w k) + 1 / (w j + w m)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    linear_combination hpt k
  rw [sum_pair_eq hw i, sum_pair_eq hw j, hQ]
  linear_combination hcomb

end Final

end OMA.P_mo_318774

theorem OMA.solution : type_of% @OMA.S_mo_318774.main := by
  intro n w hw
  exact ⟨fun i => OMA.P_mo_318774.diag hw i, fun i j hij => OMA.P_mo_318774.offdiag hw hij⟩
