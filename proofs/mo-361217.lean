import OMAStatements.S_mo_361217

/-!
Answer to MathOverflow 361217: no. Two balanced cyclic 8-bit Gray codes (found by a simulated-annealing
search that merges the cycles of a 2-factor of the 8-cube while balancing bit usage) are not related by
reversal, bit permutation and circular shift: the number of steps `i` with `t i = t (i + 2)` is invariant
under these operations, and it is `34` for the first code and `39` for the second.
-/

namespace OMA.P361217

open OMA.S_mo_361217

/-- The toggle sequence stored in a natural number, three bits per step. -/
def T (C : ℕ) : Fin 256 → Fin 8 := fun i => ⟨(C >>> (3 * i.val)) % 8, Nat.mod_lt _ (by norm_num)⟩

/-- Read a word as a number `< 256` and look up its position in a table (eight bits per entry). -/
def G (D : ℕ) (f : Fin 8 → Bool) : Fin 256 :=
  ⟨(D >>> (8 * (List.finRange 8).foldl (fun a b => a + if f b then 2 ^ b.val else 0) 0)) % 256,
    Nat.mod_lt _ (by norm_num)⟩

def C1 : ℕ := 1215816222086777181645158638269010977698231671658147951323691291552876305372331400248546366470233503772022167814588570353598943094948395573773996907612760818576432007307322231227340809696395982699339721005277005795332255191250094723
def C2 : ℕ := 574983227468370110487778574298464365135109750293009137320944083544957942432089744842858910676224887722519899051311246295024325272074157803884606703352874619020136164518121293868368912961010444387399987667565445902799344914161685742
def D1 : ℕ := 4369015506702506597847512936850912865848225906635744868988421106665114724299676733241672859965106499077018124779159504188939712741589917104043410945733769948745695115526103304388468350636905786886299280559226333028970000346440538571176866586561122590388745518914087190664672021980908813629828007277179230835469923038339181098847358003907464011899227327730261939239120081189071409605509225824980047382104190064480153775293323766412215049443506253782758099127141903415306294893682382957332467635588791982768025662301683217108272122958284059925471053910858136226460063511488153721098457339648508041513336278764974859520
def D2 : ℕ := 29808907900751780100364848478206266130593425218812243029745607805845110539491795501806048718487201739645292369038635065232123732984331139658628908325526359820586120554439703433437033681754509009016375256835044773739181917427184749273018132107675955268189835194639239612988229547664105603228929238731970236749270797664657931423686256147107614700849481360885638540383196932683234615834450161866246602804492649006640708190838284362394146406568476908957282275471307033089337690001588441798375428195264171465869884858578908165530272441392407588888664362629510763945230817712717467891749058916685630755550334219591765187840

/-- Toggled bit of step `i`, read from the code number. -/
def tn (C i : ℕ) : ℕ := (C >>> (3 * i)) % 8

/-- The word after `k` steps as a bit mask. -/
def W (C : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => W C k ^^^ 2 ^ tn C k

theorem card_fin (C k : ℕ) (hk : k ≤ 256) (b : Fin 8) :
    (Finset.univ.filter (fun i : Fin 256 => i.val < k ∧ T C i = b)).card =
      ((Finset.range k).filter (fun i => tn C i = b.val)).card := by
  apply Finset.card_nbij' (fun i : Fin 256 => i.val) (fun j : ℕ => Fin.ofNat 256 j)
  · intro i hi
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Finset.mem_range] at hi ⊢
    exact ⟨hi.1, by rw [← hi.2]; rfl⟩
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hj ⊢
    have hj' : j < 256 := lt_of_lt_of_le hj.1 hk
    have hv : (Fin.ofNat 256 j).val = j := Nat.mod_eq_of_lt hj'
    refine ⟨by rw [hv]; exact hj.1, ?_⟩
    apply Fin.ext
    show tn C (Fin.ofNat 256 j).val = b.val
    rw [hv]; exact hj.2
  · intro i _
    exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hj
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le hj.1 hk)

theorem odd_iff (C k c : ℕ) :
    Odd ((Finset.range k).filter (fun i => tn C i = c)).card ↔ (W C k).testBit c = true := by
  induction k with
  | zero => simp [W]
  | succ k ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    simp only [W, Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases h : tn C k = c
    · rw [if_pos h, Finset.card_insert_of_notMem (by simp)]
      rw [Nat.odd_add_one, ih]
      simp [h]
    · rw [if_neg h, ih]
      simp [h]

theorem word_eq (C : ℕ) (k : Fin 256) : word (T C) k.val = fun b => (W C k.val).testBit b.val := by
  funext b
  unfold word
  rw [card_fin C k.val (le_of_lt k.isLt) b]
  exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_iff]; exact odd_iff C k.val b.val)

theorem gray_of (C D : ℕ) (hG : ∀ k : Fin 256, G D (fun b => (W C k.val).testBit b.val) = k)
    (hB : ∀ b : Fin 8, (Finset.univ.filter (fun i : Fin 256 => T C i = b)).card = 32) :
    IsBalancedCyclicGray (T C) :=
  ⟨fun a b h => by
    have ha := hG a
    have hb := hG b
    simp only at h
    rw [word_eq, word_eq] at h
    rw [h] at ha
    exact ha.symm.trans hb, hB⟩

theorem g1 : IsBalancedCyclicGray (T C1) :=
  gray_of C1 D1 (by decide +kernel) (by decide +kernel)

theorem g2 : IsBalancedCyclicGray (T C2) :=
  gray_of C2 D2 (by decide +kernel) (by decide +kernel)

/-- Number of steps whose toggled bit is toggled again two steps later. -/
def inv (t : Fin 256 → Fin 8) : ℕ := (Finset.univ.filter fun i : Fin 256 => t i = t (i + 2)).card

theorem inv_eq (t t' : Fin 256 → Fin 8) (h : Equivalent t t') : inv t' = inv t := by
  obtain ⟨σ, s, h | h⟩ := h
  · unfold inv
    simp only [h, σ.injective.eq_iff]
    apply Finset.card_nbij' (fun i => s + i) (fun j => j - s)
    · intro i hi
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
      rw [hi, add_assoc]
    · intro j hj
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj ⊢
      have e1 : s + (j - s) = j := by abel
      have e2 : s + (j - s + 2) = j + 2 := by abel
      rw [e1, e2]; exact hj
    · intro i _; simp
    · intro j _; simp
  · unfold inv
    simp only [h, σ.injective.eq_iff]
    apply Finset.card_nbij' (fun i => s - (i + 2)) (fun j => s - (j + 2))
    · intro i hi
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
      have e : s - (i + 2) + 2 = s - i := by abel
      rw [e]; exact hi.symm
    · intro j hj
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj ⊢
      have e1 : s - (s - (j + 2) + 2) = j := by abel
      have e3 : s - (s - (j + 2)) = j + 2 := by abel
      rw [e3, e1]; exact hj.symm
    · intro i _; simp only; abel
    · intro j _; simp only; abel

end OMA.P361217

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361217.main) := by
  intro h
  have := OMA.P361217.inv_eq _ _ (h _ _ OMA.P361217.g1 OMA.P361217.g2)
  revert this
  decide +kernel
