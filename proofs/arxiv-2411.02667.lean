import OMAStatements.S_arxiv_2411_02667

/-! Proof of Question 6 of Alofi-Dukes (arXiv:2411.02667):
    2 * |Sto(K_{m,n})| <= n^(m-1) * m^n with equality iff m = 2. -/

namespace OMA.AlofiDukes2411

open Finset OMA.S_arxiv_2411_02667
open scoped Classical

private abbrev K (m n : ℕ) := completeBipartiteGraph (Fin m) (Fin n)

private abbrev sink (m n : ℕ) (hm : 2 ≤ m) : Fin m ⊕ Fin n :=
  Sum.inl ⟨0, by omega⟩

private lemma deg_inl (m n : ℕ) (i : Fin m) : (K m n).degree (Sum.inl i) = n := by
  rw [SimpleGraph.degree]
  have h : (K m n).neighborFinset (Sum.inl i) = Finset.univ.image Sum.inr := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    cases v <;> simp [K, completeBipartiteGraph]
  rw [h, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]

private lemma deg_inr (m n : ℕ) (j : Fin n) : (K m n).degree (Sum.inr j) = m := by
  rw [SimpleGraph.degree]
  have h : (K m n).neighborFinset (Sum.inr j) = Finset.univ.image Sum.inl := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    cases v <;> simp [K, completeBipartiteGraph]
  rw [h, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]

private lemma sum_nonsink_add {α : Type*} [Fintype α] [DecidableEq α] (s : α) (f : α → ℕ) :
    (∑ v : {v : α // v ≠ s}, f v.1) + f s = ∑ v : α, f v := by
  have h1 : ∑ v : {v : α // v ≠ s}, f v.1 = ∑ a ∈ Finset.univ.erase s, f a := by
    symm
    exact Finset.sum_subtype (Finset.univ.erase s) (by simp) f
  rw [h1]
  exact Finset.sum_erase_add Finset.univ f (Finset.mem_univ s)

private lemma prod_nonsink_mul {α : Type*} [Fintype α] [DecidableEq α] (s : α) (f : α → ℕ) :
    (∏ v : {v : α // v ≠ s}, f v.1) * f s = ∏ v : α, f v := by
  have h1 : ∏ v : {v : α // v ≠ s}, f v.1 = ∏ a ∈ Finset.univ.erase s, f a := by
    symm
    exact Finset.prod_subtype (Finset.univ.erase s) (by simp) f
  rw [h1]
  exact Finset.prod_erase_mul Finset.univ f (Finset.mem_univ s)

private lemma sum_indeg_eq (m n : ℕ) (O : Fin m ⊕ Fin n → Fin m ⊕ Fin n → Bool)
    (hO : IsOrientation (K m n) O) :
    ∑ v : Fin m ⊕ Fin n, indeg (K m n) O v = m * n := by
  have hsplit :
      ∑ v : Fin m ⊕ Fin n, indeg (K m n) O v =
        (∑ i : Fin m, ∑ j : Fin n, if O (Sum.inr j) (Sum.inl i) = true then 1 else 0) +
        (∑ j : Fin n, ∑ i : Fin m, if O (Sum.inl i) (Sum.inr j) = true then 1 else 0) := by
    rw [Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      unfold indeg
      rw [Finset.card_filter, Fintype.sum_sum_type]
      simp [K, completeBipartiteGraph]
    · refine Finset.sum_congr rfl fun j _ => ?_
      unfold indeg
      rw [Finset.card_filter, Fintype.sum_sum_type]
      simp [K, completeBipartiteGraph]
  rw [hsplit, Finset.sum_comm (s := (Finset.univ : Finset (Fin n))), ← Finset.sum_add_distrib]
  have hpair : ∀ (i : Fin m) (j : Fin n),
      (if O (Sum.inr j) (Sum.inl i) = true then 1 else 0) +
      (if O (Sum.inl i) (Sum.inr j) = true then 1 else 0) = 1 := by
    intro i j
    have hadj : (K m n).Adj (Sum.inl i) (Sum.inr j) := Or.inl ⟨rfl, rfl⟩
    have hiff := hO (Sum.inl i) (Sum.inr j) hadj
    cases h1 : O (Sum.inl i) (Sum.inr j) <;> cases h2 : O (Sum.inr j) (Sum.inl i) <;> simp_all
  calc ∑ i : Fin m, ((∑ j : Fin n, if O (Sum.inr j) (Sum.inl i) = true then 1 else 0) +
          ∑ j : Fin n, if O (Sum.inl i) (Sum.inr j) = true then 1 else 0)
      = ∑ i : Fin m, ∑ j : Fin n, ((if O (Sum.inr j) (Sum.inl i) = true then 1 else 0) +
          if O (Sum.inl i) (Sum.inr j) = true then 1 else 0) := by
        refine Finset.sum_congr rfl fun i _ => (Finset.sum_add_distrib).symm
    _ = ∑ _i : Fin m, ∑ _j : Fin n, 1 := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hpair i j
    _ = m * n := by simp

private lemma sum_deg_nonsink (m n : ℕ) (hm : 2 ≤ m) :
    ∑ v : {v : Fin m ⊕ Fin n // v ≠ sink m n hm}, (K m n).degree v.1 = (2 * m - 1) * n := by
  have htot : ∑ v : Fin m ⊕ Fin n, (K m n).degree v = 2 * m * n := by
    rw [Fintype.sum_sum_type]
    simp [deg_inl, deg_inr]
    ring
  have hs : (K m n).degree (sink m n hm) = n := deg_inl m n ⟨0, by omega⟩
  have hsub := sum_nonsink_add (sink m n hm) (fun v => (K m n).degree v)
  rw [htot, hs] at hsub
  have h1 : (2 * m - 1) * n + n = 2 * m * n := by
    have : 1 ≤ 2 * m := by omega
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (by nlinarith)]
  omega

private lemma card_nonsink (m n : ℕ) (hm : 2 ≤ m) :
    Fintype.card {v : Fin m ⊕ Fin n // v ≠ sink m n hm} = m + n - 1 := by
  have h := sum_nonsink_add (sink m n hm) (fun _ : Fin m ⊕ Fin n => (1 : ℕ))
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    Fintype.card_sum, Fintype.card_fin] at h
  omega

private lemma card_stable_eq (m n : ℕ) (hm : 2 ≤ m) :
    Fintype.card (Stable (K m n) (sink m n hm)) = n ^ (m - 1) * m ^ n := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  have hprod := prod_nonsink_mul (sink m n hm) (fun v => (K m n).degree v)
  have htot : ∏ v : Fin m ⊕ Fin n, (K m n).degree v = n ^ m * m ^ n := by
    rw [Fintype.prod_sum_type]
    simp [deg_inl, deg_inr]
  rw [htot, deg_inl] at hprod
  by_cases hn : n = 0
  · subst hn
    have hzero : (0 : ℕ) ^ (m - 1) = 0 := zero_pow (by omega)
    rw [hzero, zero_mul]
    have hex : ∃ v : {v : Fin m ⊕ Fin 0 // v ≠ sink m 0 hm}, (K m 0).degree v.1 = 0 :=
      ⟨⟨Sum.inl ⟨1, by omega⟩, by simp [sink]⟩, deg_inl m 0 ⟨1, by omega⟩⟩
    obtain ⟨v0, hv0⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ v0) hv0
  · have hm_eq : n ^ m * m ^ n = (n ^ (m - 1) * m ^ n) * n := by
      have : n ^ m = n ^ (m - 1) * n := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
      rw [this]; ring
    rw [hm_eq] at hprod
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hn) hprod

private lemma sum_ge_of_mem_sto {m n : ℕ} (hm : 2 ≤ m)
    {c : Stable (K m n) (sink m n hm)}
    (hc : c ∈ Sto (K m n) (sink m n hm)) :
    (m - 1) * n ≤ ∑ v, (c v).val := by
  have hmem := (Finset.mem_filter.mp hc).2
  obtain ⟨O, hO, hcompat⟩ := hmem
  have hsum_deg := sum_deg_nonsink m n hm
  have hsum_in : ∑ v : {v : Fin m ⊕ Fin n // v ≠ sink m n hm}, indeg (K m n) O v.1 ≤ m * n := by
    have htot := sum_indeg_eq m n O hO
    have hsub := sum_nonsink_add (sink m n hm) (fun v => indeg (K m n) O v)
    omega
  have hle : ∑ v : {v : Fin m ⊕ Fin n // v ≠ sink m n hm}, (K m n).degree v.1 ≤
      (∑ v : {v : Fin m ⊕ Fin n // v ≠ sink m n hm}, indeg (K m n) O v.1) +
      ∑ v : {v : Fin m ⊕ Fin n // v ≠ sink m n hm}, (c v).val := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => hcompat v
  have hdiff : (2 * m - 1) * n = m * n + (m - 1) * n := by
    rw [← Nat.add_mul]
    congr 1
    omega
  omega

private def compCfg {m n : ℕ} (hm : 2 ≤ m)
    (c : Stable (K m n) (sink m n hm)) :
    Stable (K m n) (sink m n hm) :=
  fun v => ⟨(K m n).degree v.1 - 1 - (c v).val, by have := (c v).isLt; omega⟩

private lemma compCfg_invol {m n : ℕ} (hm : 2 ≤ m)
    (c : Stable (K m n) (sink m n hm)) :
    compCfg hm (compCfg hm c) = c := by
  funext v
  apply Fin.ext
  dsimp only [compCfg]
  have := (c v).isLt
  omega

private lemma sum_add_compCfg {m n : ℕ} (hm : 2 ≤ m)
    (c : Stable (K m n) (sink m n hm)) :
    (∑ v, (c v).val) + (∑ v, (compCfg hm c v).val) = (2 * m - 1) * n - (m + n - 1) := by
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ v : {v : Fin m ⊕ Fin n // v ≠ sink m n hm},
      (c v).val + (compCfg hm c v).val + 1 = (K m n).degree v.1 := by
    intro v
    dsimp only [compCfg]
    have hlt := (c v).isLt
    omega
  have hsum1 :
      (∑ v : {v : Fin m ⊕ Fin n // v ≠ sink m n hm}, ((c v).val + (compCfg hm c v).val)) +
        Fintype.card {v : Fin m ⊕ Fin n // v ≠ sink m n hm} =
      ∑ v : {v : Fin m ⊕ Fin n // v ≠ sink m n hm}, (K m n).degree v.1 := by
    have : ∑ v : {v : Fin m ⊕ Fin n // v ≠ sink m n hm}, ((c v).val + (compCfg hm c v).val + 1) =
        (∑ v : {v : Fin m ⊕ Fin n // v ≠ sink m n hm}, ((c v).val + (compCfg hm c v).val)) +
          Fintype.card {v : Fin m ⊕ Fin n // v ≠ sink m n hm} := by
      rw [Finset.sum_add_distrib]
      simp
    rw [← this]
    exact Finset.sum_congr rfl fun v _ => hterm v
  have hdeg := sum_deg_nonsink m n hm
  have hcard := card_nonsink m n hm
  rw [hdeg, hcard] at hsum1
  omega

private lemma mem_sto_two_iff {n : ℕ}
    (c : Stable (K 2 n) (sink 2 n le_rfl)) :
    c ∈ Sto (K 2 n) (sink 2 n le_rfl) ↔ n ≤ ∑ v, (c v).val := by
  constructor
  · intro hc
    simpa using sum_ge_of_mem_sto (m := 2) (n := n) (by omega) hc
  · intro hsum
    rw [Sto, Finset.mem_filter]
    refine ⟨Finset.mem_univ c, ?_⟩
    let O : Fin 2 ⊕ Fin n → Fin 2 ⊕ Fin n → Bool := fun a b =>
      match a, b with
      | Sum.inl i, Sum.inr j =>
          if i.val = 0 then true
          else decide ((c ⟨Sum.inr j, by simp [sink]⟩).val = 0)
      | Sum.inr j, Sum.inl i =>
          if i.val = 0 then false
          else decide ((c ⟨Sum.inr j, by simp [sink]⟩).val ≠ 0)
      | _, _ => false
    refine ⟨O, ?_, ?_⟩
    · intro a b hab
      rcases a with i | j <;> rcases b with i' | j'
      · simp [K, completeBipartiteGraph] at hab
      · fin_cases i <;> simp [O]
      · fin_cases i' <;> simp [O]
      · simp [K, completeBipartiteGraph] at hab
    · intro ⟨v, hv⟩
      rcases v with i | j
      · fin_cases i
        · exact absurd rfl hv
        · have hdeg_u : (K 2 n).degree (Sum.inl (1 : Fin 2)) = n := deg_inl 2 n 1
          have hind : indeg (K 2 n) O (Sum.inl (1 : Fin 2)) =
              ∑ j : Fin n, (c ⟨Sum.inr j, by simp [sink]⟩).val := by
            unfold indeg
            rw [Finset.card_filter, Fintype.sum_sum_type]
            have hzero : ∑ x : Fin 2, (if (K 2 n).Adj (Sum.inl x) (Sum.inl (1 : Fin 2)) ∧
                O (Sum.inl x) (Sum.inl (1 : Fin 2)) = true then 1 else 0) = 0 := by
              simp [K, completeBipartiteGraph]
            rw [hzero, zero_add]
            refine Finset.sum_congr rfl fun j _ => ?_
            have h1 := (c ⟨Sum.inr j, by simp [sink]⟩).isLt
            have h2 : (K 2 n).degree (Sum.inr j) = 2 := deg_inr 2 n j
            have hlt : (c ⟨Sum.inr j, by simp [sink]⟩).val < 2 := by
              change _ < (K 2 n).degree (Sum.inr j) at h1
              omega
            have hadj : (K 2 n).Adj (Sum.inr j) (Sum.inl (1 : Fin 2)) := Or.inr ⟨rfl, rfl⟩
            have h1ne : ((1 : Fin 2).val) ≠ 0 := by decide
            simp only [hadj, true_and, O, h1ne, ↓reduceIte, decide_eq_true_eq]
            split_ifs <;> omega
          have hsum_split : ∑ v : {v : Fin 2 ⊕ Fin n // v ≠ sink 2 n (by omega)}, (c v).val =
              (c ⟨Sum.inl (1 : Fin 2), hv⟩).val + ∑ j : Fin n, (c ⟨Sum.inr j, by simp [sink]⟩).val := by
            have h1 := sum_nonsink_add (sink 2 n le_rfl)
              (fun w => if hw : w = sink 2 n (by omega) then 0 else (c ⟨w, hw⟩).val)
            simp only [↓reduceDIte, add_zero] at h1
            have h2 : ∑ v : {v : Fin 2 ⊕ Fin n // v ≠ sink 2 n (by omega)}, (c v).val =
                ∑ v : {v : Fin 2 ⊕ Fin n // v ≠ sink 2 n (by omega)},
                  if hw : v.1 = sink 2 n (by omega) then 0 else (c ⟨v.1, hw⟩).val := by
              refine Finset.sum_congr rfl fun v _ => ?_
              simp [v.2]
            rw [h2, h1, Fintype.sum_sum_type]
            have hleft : ∑ i : Fin 2,
                (if hw : (Sum.inl i : Fin 2 ⊕ Fin n) = sink 2 n (by omega) then 0 else (c ⟨Sum.inl i, hw⟩).val) =
                (c ⟨Sum.inl (1 : Fin 2), hv⟩).val := by
              rw [Fin.sum_univ_two]
              simp [sink]
            rw [hleft]
            congr 1
          change (K 2 n).degree (Sum.inl (1 : Fin 2)) ≤
            indeg (K 2 n) O (Sum.inl (1 : Fin 2)) + (c ⟨Sum.inl (1 : Fin 2), hv⟩).val
          omega
      · have hdeg_v : (K 2 n).degree (Sum.inr j) = 2 := deg_inr 2 n j
        have hind : indeg (K 2 n) O (Sum.inr j) =
            1 + if (c ⟨Sum.inr j, hv⟩).val = 0 then 1 else 0 := by
          unfold indeg
          rw [Finset.card_filter, Fintype.sum_sum_type]
          have hzero : ∑ y : Fin n, (if (K 2 n).Adj (Sum.inr y) (Sum.inr j) ∧
              O (Sum.inr y) (Sum.inr j) = true then 1 else 0) = 0 := by
            simp [K, completeBipartiteGraph]
          rw [hzero, add_zero, Fin.sum_univ_two]
          simp [K, completeBipartiteGraph, O]
        change (K 2 n).degree (Sum.inr j) ≤ indeg (K 2 n) O (Sum.inr j) + (c ⟨Sum.inr j, hv⟩).val
        exact le_trans (le_of_eq hdeg_v) (by rw [hind]; split_ifs <;> omega)

end OMA.AlofiDukes2411

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_02667.main := by
  classical
  intro m n hm hn
  open OMA.AlofiDukes2411 OMA.S_arxiv_2411_02667 in
  set S := Sto (K m n) (sink m n hm)
  set T := S.image (compCfg hm)
  have hcardT : T.card = S.card :=
    Finset.card_image_of_injective S fun a b hab => by
      have := congrArg (compCfg hm) hab
      rwa [compCfg_invol, compCfg_invol] at this
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro c hcS hcT
    obtain ⟨c', hc'S, hceq⟩ := Finset.mem_image.mp hcT
    have h1 := sum_ge_of_mem_sto hm hcS
    have h2 := sum_ge_of_mem_sto hm hc'S
    have hsum := sum_add_compCfg hm c'
    rw [← hceq] at h1
    have h2m : (2 * m - 1) * n = 2 * ((m - 1) * n) + n := by
      have : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
      rw [this, Nat.add_mul, one_mul, mul_assoc]
    have hle_sub : m + n - 1 ≤ (2 * m - 1) * n := by
      have : 1 ≤ m - 1 := by omega
      have : m - 1 ≤ (m - 1) * n := Nat.le_mul_of_pos_right _ (by omega)
      omega
    omega
  have hle_total : 2 * S.card ≤ n ^ (m - 1) * m ^ n := by
    calc 2 * S.card = S.card + T.card := by omega
      _ = (S ∪ T).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ Fintype.card (Stable (K m n) (sink m n hm)) := Finset.card_le_univ (S ∪ T)
      _ = n ^ (m - 1) * m ^ n := card_stable_eq m n hm
  refine ⟨hle_total, ?_⟩
  constructor
  · intro heq
    by_contra hmne2
    have hm3 : 3 ≤ m := by omega
    let c0 : Stable (K m n) (sink m n hm) := fun v =>
      match v.1 with
      | Sum.inl _ => ⟨0, by rw [deg_inl]; omega⟩
      | Sum.inr j =>
          if j.val = 0 then ⟨m - 2, by rw [deg_inr]; omega⟩
          else ⟨m - 1, by rw [deg_inr]; omega⟩
    have hsum_c0 : ∑ v, (c0 v).val = (m - 1) * n - 1 := by
      have h1 := sum_nonsink_add (sink m n hm)
        (fun w => if hw : w = sink m n hm then 0 else (c0 ⟨w, hw⟩).val)
      simp only [↓reduceDIte, add_zero] at h1
      have h2 : ∑ v : {v : Fin m ⊕ Fin n // v ≠ sink m n hm}, (c0 v).val =
          ∑ v : {v : Fin m ⊕ Fin n // v ≠ sink m n hm},
            if hw : v.1 = sink m n hm then 0 else (c0 ⟨v.1, hw⟩).val := by
        refine Finset.sum_congr rfl fun v _ => ?_
        simp [v.2]
      rw [h2, h1, Fintype.sum_sum_type]
      have hleft : ∑ i : Fin m,
          (if hw : (Sum.inl i : Fin m ⊕ Fin n) = sink m n hm then 0 else (c0 ⟨Sum.inl i, hw⟩).val) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        split_ifs <;> simp [c0]
      rw [hleft, zero_add]
      have hright : ∑ j : Fin n,
          (if hw : (Sum.inr j : Fin m ⊕ Fin n) = sink m n hm then 0 else (c0 ⟨Sum.inr j, hw⟩).val) =
          ∑ j : Fin n, (if j.val = 0 then m - 2 else m - 1) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [sink, reduceCtorEq, ↓reduceDIte, c0]
        split_ifs <;> rfl
      rw [hright]
      let j0 : Fin n := ⟨0, by omega⟩
      have hadd := Finset.sum_erase_add Finset.univ
        (fun j : Fin n => if j.val = 0 then m - 2 else m - 1) (Finset.mem_univ j0)
      have herase : ∑ j ∈ Finset.univ.erase j0, (if j.val = 0 then m - 2 else m - 1) =
          (n - 1) * (m - 1) := by
        have hconst : ∀ j ∈ Finset.univ.erase j0, (if j.val = 0 then m - 2 else m - 1) = m - 1 := by
          intro j hj
          have hne : j ≠ j0 := Finset.ne_of_mem_erase hj
          have hval : j.val ≠ 0 := fun h => hne (Fin.ext h)
          simp [hval]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
      rw [herase] at hadd
      simp only [j0, ↓reduceIte] at hadd
      have hmul : (n - 1) * (m - 1) + (m - 1) = (m - 1) * n := by
        rw [mul_comm (m - 1) n]
        conv_rhs => rw [show n = (n - 1) + 1 by omega, Nat.add_mul, one_mul]
      omega
    have hc0_notS : c0 ∉ S := by
      intro hmem
      have hge := sum_ge_of_mem_sto hm hmem
      rw [hsum_c0] at hge
      have hpos : 1 ≤ (m - 1) * n := Nat.mul_pos (by omega) (by omega)
      omega
    have hc0_notT : c0 ∉ T := by
      intro hmem
      obtain ⟨c', hc'S, hceq⟩ := Finset.mem_image.mp hmem
      have hge := sum_ge_of_mem_sto hm hc'S
      have hsum := sum_add_compCfg hm c'
      rw [hceq, hsum_c0] at hsum
      have h2m : (2 * m - 1) * n = 2 * ((m - 1) * n) + n := by
        have : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
        rw [this, Nat.add_mul, one_mul, mul_assoc]
      have hpos : 1 ≤ (m - 1) * n := Nat.mul_pos (by omega) (by omega)
      omega
    have hlt : (S ∪ T).card < Fintype.card (Stable (K m n) (sink m n hm)) := by
      rw [← Finset.card_univ]
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h => by
        have : c0 ∈ S ∪ T := h ▸ Finset.mem_univ c0
        rcases Finset.mem_union.mp this with h1 | h2
        · exact hc0_notS h1
        · exact hc0_notT h2⟩)
    rw [Finset.card_union_of_disjoint hdisj, hcardT, card_stable_eq m n hm] at hlt
    omega
  · intro hm2
    subst hm2
    have huniv : S ∪ T = Finset.univ := by
      ext c
      simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      by_cases hsum : n ≤ ∑ v, (c v).val
      · exact Or.inl ((mem_sto_two_iff c).mpr hsum)
      · refine Or.inr (Finset.mem_image.mpr ⟨compCfg (by omega) c, ?_, compCfg_invol (by omega) c⟩)
        rw [mem_sto_two_iff]
        have hadd := sum_add_compCfg (m := 2) (n := n) (by omega) c
        have hval : (2 * 2 - 1) * n - (2 + n - 1) = 2 * n - 1 := by omega
        rw [hval] at hadd
        omega
    have hcard := congrArg Finset.card huniv
    rw [Finset.card_union_of_disjoint hdisj, hcardT, Finset.card_univ, card_stable_eq 2 n (by omega)] at hcard
    omega
