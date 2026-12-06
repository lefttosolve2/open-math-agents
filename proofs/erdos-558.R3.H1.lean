import OMAReductions.R_erdos_558_R3

/-!
Proof of `erdos-558.R3.H1`:
1. Upper bound `R k 2 2 ≤ k^2 + k + 2` by counting monochromatic cherries and Cauchy-Schwarz.
2. Lower bound `p^2 < R k 2 2` for every prime `p ≤ k` via the symmetric coloring
   `(x1, y1), (x2, y2) ↦ x1 * x2 + y1 + y2` in `ZMod p`.
-/

open OMA.S_erdos_558

private lemma forces_mono {k s t m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (h : Forces k s t m₁) :
    Forces k s t m₂ := by
  intro c
  let f : Fin m₁ ↪ Fin m₂ := Fin.castLEEmb hle
  obtain ⟨i, S, T, hdisj, hS, hT, hcol⟩ := h (fun e => c (Sym2.map f e))
  refine ⟨i, S.map f, T.map f, ?_,
    by rw [Finset.card_map, hS], by rw [Finset.card_map, hT], ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, hEq⟩ := Finset.mem_map.mp hy
    exact Finset.disjoint_left.mp hdisj ha (f.injective hEq ▸ hb)
  intro u hu v hv
  obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
  obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
  exact hcol u' hu' v' hv'

private lemma forces_upper (k : ℕ) : Forces k 2 2 (k ^ 2 + k + 2) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · intro c
    exact (c s(⟨0, by decide⟩, ⟨0, by decide⟩)).elim0
  set n := k ^ 2 + k + 2
  intro c
  by_contra hno
  let N (v : Fin n) (i : Fin k) : Finset (Fin n) :=
    (Finset.univ.erase v).filter (fun u => c s(v, u) = i)
  let Cherries : Finset (Fin k × Fin n × Fin n × Fin n) :=
    Finset.univ.filter (fun t =>
      t.2.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.1 ∧ t.2.2.2 ≠ t.2.1 ∧
      c s(t.2.1, t.2.2.1) = t.1 ∧ c s(t.2.1, t.2.2.2) = t.1)
  have hsum_deg : ∀ v : Fin n, ∑ i : Fin k, (N v i).card = n - 1 := by
    intro v
    have hcard := Finset.card_eq_sum_card_fiberwise
      (f := fun u : Fin n => c s(v, u)) (s := Finset.univ.erase v) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    have herase : (Finset.univ.erase v).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]
    rw [herase] at hcard
    exact hcard.symm
  have hlower_v : ∀ v : Fin n,
      (n - 1) ^ 2 ≤ k * (∑ i : Fin k, (N v i).offDiag.card) + k * (n - 1) := by
    intro v
    have hcsZ : (∑ i : Fin k, ((N v i).card : ℤ)) ^ 2 ≤
        ((Finset.univ : Finset (Fin k)).card : ℤ) * ∑ i : Fin k, ((N v i).card : ℤ) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hcs : (∑ i : Fin k, (N v i).card) ^ 2 ≤ k * ∑ i : Fin k, (N v i).card ^ 2 := by
      rw [Finset.card_fin] at hcsZ
      exact_mod_cast hcsZ
    rw [hsum_deg v] at hcs
    have hoff : ∀ i : Fin k, (N v i).card ^ 2 = (N v i).offDiag.card + (N v i).card := by
      intro i
      rw [Finset.offDiag_card, sq]
      have hle : (N v i).card ≤ (N v i).card * (N v i).card := Nat.le_mul_self _
      omega
    have hsum_sq : ∑ i : Fin k, (N v i).card ^ 2 =
        (∑ i : Fin k, (N v i).offDiag.card) + (n - 1) := by
      rw [Finset.sum_congr rfl (fun i _ => hoff i), Finset.sum_add_distrib, hsum_deg v]
    rw [hsum_sq, mul_add] at hcs
    exact hcs
  have hcherries_eq :
      Cherries.card = ∑ v : Fin n, ∑ i : Fin k, (N v i).offDiag.card := by
    have hbi : Cherries =
        Finset.univ.biUnion (fun v : Fin n =>
          Finset.univ.biUnion (fun i : Fin k =>
            (N v i).offDiag.map
              ⟨fun p => (i, v, p.1, p.2), fun p q h => by
                simp only [Prod.mk.injEq] at h
                exact Prod.ext h.2.2.1 h.2.2.2⟩)) := by
      ext ⟨i, v, u, w⟩
      simp only [Cherries, N, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_map, Finset.mem_offDiag, Finset.mem_erase, Prod.exists]
      constructor
      · rintro ⟨huw, huv, hwv, h1, h2⟩
        exact ⟨v, i, u, w, ⟨⟨⟨huv, trivial⟩, h1⟩, ⟨⟨hwv, trivial⟩, h2⟩, huw⟩, rfl⟩
      · rintro ⟨v', i', u', w', ⟨⟨⟨huv, _⟩, h1⟩, ⟨⟨hwv, _⟩, h2⟩, huw⟩, hEq⟩
        cases hEq
        exact ⟨huw, huv, hwv, h1, h2⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl (fun i _ => Finset.card_map _)
      · intro i1 _ i2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        rintro ⟨i, v', u, w⟩ h1 h2
        obtain ⟨p1, _, hp1⟩ := Finset.mem_map.mp h1
        obtain ⟨p2, _, hp2⟩ := Finset.mem_map.mp h2
        have e1 : i1 = i := congrArg Prod.fst hp1
        have e2 : i2 = i := congrArg Prod.fst hp2
        exact hne (e1.trans e2.symm)
    · intro v1 _ v2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨i, v', u, w⟩ h1 h2
      obtain ⟨_, _, h1'⟩ := Finset.mem_biUnion.mp h1
      obtain ⟨_, _, h2'⟩ := Finset.mem_biUnion.mp h2
      obtain ⟨p1, _, hp1⟩ := Finset.mem_map.mp h1'
      obtain ⟨p2, _, hp2⟩ := Finset.mem_map.mp h2'
      have e1 : v1 = v' := congrArg (fun x => x.2.1) hp1
      have e2 : v2 = v' := congrArg (fun x => x.2.1) hp2
      exact hne (e1.trans e2.symm)
  have hlower : n * (n - 1) ^ 2 ≤ k * Cherries.card + k * n * (n - 1) := by
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun v _ => hlower_v v)
    rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← hcherries_eq, Finset.sum_const, Finset.card_fin, smul_eq_mul] at hsum
    have : n * (k * (n - 1)) = k * n * (n - 1) := by ring
    omega
  have hupper : Cherries.card ≤ k * n * (n - 1) := by
    let proj : Fin k × Fin n × Fin n × Fin n → Fin k × Fin n × Fin n :=
      fun t => (t.1, t.2.2.1, t.2.2.2)
    let Target : Finset (Fin k × Fin n × Fin n) :=
      (Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin n)).offDiag
    have hmaps : ∀ t ∈ Cherries, proj t ∈ Target := by
      rintro ⟨i, v, u, w⟩ ht
      simp only [Cherries, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      simp only [Target, proj, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_offDiag]
      exact ht.1
    have hinj : Set.InjOn proj (Cherries : Set (Fin k × Fin n × Fin n × Fin n)) := by
      rintro ⟨i1, v1, u1, w1⟩ h1 ⟨i2, v2, u2, w2⟩ h2 hpeq
      simp only [proj, Prod.mk.injEq] at hpeq
      rcases hpeq with ⟨rfl, rfl, rfl⟩
      simp only [Finset.mem_coe, Cherries, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      by_contra hne
      have hvne : v1 ≠ v2 := fun h => hne (by subst h; rfl)
      apply hno
      refine ⟨i1, {v1, v2}, {u1, w1}, ?_, Finset.card_pair hvne, Finset.card_pair h1.1, ?_⟩
      · rw [Finset.disjoint_left]
        intro x hxS hxT
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxS hxT
        rcases hxS with rfl | rfl <;> rcases hxT with h | h
        · exact h1.2.1 h.symm
        · exact h1.2.2.1 h.symm
        · exact h2.2.1 h.symm
        · exact h2.2.2.1 h.symm
      · intro x hx y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact h1.2.2.2.1
        · exact h1.2.2.2.2
        · exact h2.2.2.2.1
        · exact h2.2.2.2.2
    have hcard_le := Finset.card_le_card_of_injOn proj hmaps hinj
    have htarget_card : Target.card = k * n * (n - 1) := by
      rw [Finset.card_product, Finset.card_fin, Finset.offDiag_card, Finset.card_fin]
      have hsub : n * n - n = n * (n - 1) := by
        cases n with
        | zero => simp
        | succ m => simp [Nat.mul_succ]
      rw [hsub, mul_assoc]
    omega
  have hcomb : n * (n - 1) ^ 2 ≤ (k ^ 2 + k) * n * (n - 1) := by
    have hmul : k * Cherries.card ≤ k * (k * n * (n - 1)) := Nat.mul_le_mul_left k hupper
    have : k * (k * n * (n - 1)) + k * n * (n - 1) = (k ^ 2 + k) * n * (n - 1) := by ring
    omega
  have hnm1 : n - 1 = k ^ 2 + k + 1 := by omega
  rw [hnm1] at hcomb
  have hpos : 0 < n * (k ^ 2 + k + 1) := by positivity
  have hstep : n * (k ^ 2 + k + 1) * (k ^ 2 + k + 1) ≤ n * (k ^ 2 + k + 1) * (k ^ 2 + k) := by
    have h1 : n * (k ^ 2 + k + 1) ^ 2 = n * (k ^ 2 + k + 1) * (k ^ 2 + k + 1) := by ring
    have h2 : (k ^ 2 + k) * n * (k ^ 2 + k + 1) = n * (k ^ 2 + k + 1) * (k ^ 2 + k) := by ring
    omega
  have hbad := Nat.le_of_mul_le_mul_left hstep hpos
  omega

private lemma not_forces_prime_sq {k p : ℕ} (hp : p.Prime) (hpk : p ≤ k) :
    ¬ Forces k 2 2 (p ^ 2) := by
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have hcard_eq : Fintype.card (Fin (p ^ 2)) = Fintype.card (ZMod p × ZMod p) := by
    rw [Fintype.card_fin, Fintype.card_prod, ZMod.card, sq]
  let e : Fin (p ^ 2) ≃ ZMod p × ZMod p := Fintype.equivOfCardEq hcard_eq
  let colZ (u v : Fin (p ^ 2)) : ZMod p :=
    (e u).1 * (e v).1 + (e u).2 + (e v).2
  have hsymm : ∀ u v, colZ u v = colZ v u := fun u v => by
    dsimp [colZ]; ring
  let colFin (u v : Fin (p ^ 2)) : Fin k :=
    ⟨(colZ u v).val, lt_of_lt_of_le (ZMod.val_lt _) hpk⟩
  have hsymmFin : ∀ u v, colFin u v = colFin v u := fun u v => by
    apply Fin.ext
    dsimp [colFin]
    rw [hsymm]
  let c : Sym2 (Fin (p ^ 2)) → Fin k := Sym2.lift ⟨colFin, hsymmFin⟩
  intro hF
  obtain ⟨i, S, T, _, hS, hT, hcol⟩ := hF c
  obtain ⟨u1, u2, hu_ne, rfl⟩ := Finset.card_eq_two.mp hS
  obtain ⟨v1, v2, hv_ne, rfl⟩ := Finset.card_eq_two.mp hT
  have hval : ∀ u ∈ ({u1, u2} : Finset (Fin (p ^ 2))),
      ∀ v ∈ ({v1, v2} : Finset (Fin (p ^ 2))), (colZ u v).val = i.val := by
    intro u hu v hv
    have h := hcol u hu v hv
    exact congrArg Fin.val h
  have h11 : colZ u1 v1 = colZ u2 v1 :=
    ZMod.val_injective p ((hval u1 (by simp) v1 (by simp)).trans
      (hval u2 (by simp) v1 (by simp)).symm)
  have h12 : colZ u1 v2 = colZ u2 v2 :=
    ZMod.val_injective p ((hval u1 (by simp) v2 (by simp)).trans
      (hval u2 (by simp) v2 (by simp)).symm)
  have h13 : colZ u1 v1 = colZ u1 v2 :=
    ZMod.val_injective p ((hval u1 (by simp) v1 (by simp)).trans
      (hval u1 (by simp) v2 (by simp)).symm)
  dsimp [colZ] at h11 h12 h13
  have hprod : ((e u1).1 - (e u2).1) * ((e v1).1 - (e v2).1) = 0 := by
    linear_combination h11 - h12
  rcases mul_eq_zero.mp hprod with ha | hc
  · have ha' : (e u1).1 = (e u2).1 := sub_eq_zero.mp ha
    have hb' : (e u1).2 = (e u2).2 := by linear_combination h11 - (e v1).1 * ha
    have heq : e u1 = e u2 := Prod.ext ha' hb'
    exact hu_ne (e.injective heq)
  · have hc' : (e v1).1 = (e v2).1 := sub_eq_zero.mp hc
    have hd' : (e v1).2 = (e v2).2 := by linear_combination h13 - (e u1).1 * hc
    have heq : e v1 = e v2 := Prod.ext hc' hd'
    exact hv_ne (e.injective heq)

theorem OMA.solution : OMA.R_erdos_558_R3.H1 := by
  intro k
  have hup : Forces k 2 2 (k ^ 2 + k + 2) := forces_upper k
  refine ⟨Nat.sInf_le hup, ?_⟩
  intro p hp hpk
  by_contra hle
  have hle' : R k 2 2 ≤ p ^ 2 := by omega
  have hR : Forces k 2 2 (R k 2 2) := Nat.sInf_mem (s := {m : ℕ | Forces k 2 2 m}) ⟨k ^ 2 + k + 2, hup⟩
  exact not_forces_prime_sq hp hpk (forces_mono hle' hR)
