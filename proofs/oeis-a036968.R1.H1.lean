import OMAReductions.R_oeis_a036968_R1

open Finset OMA.S_oeis_a036968

namespace Kre

theorem kuniq (K L : ℕ → ℕ → ℤ)
    (k0 : ∀ m, K m 0 = 0) (k1 : K 0 1 = 1)
    (k2 : ∀ m j, j ≤ m + 1 → K (m + 1) (2 * j + 1) =
      K (m + 1) (2 * j) + ∑ i ∈ Finset.Icc (2 * j) (2 * m + 1), K m i)
    (k3 : ∀ m j, j ≤ m → K (m + 1) (2 * j + 2) =
      K (m + 1) (2 * j + 1) - ∑ i ∈ Finset.Icc 1 (2 * j), K m i)
    (l0 : ∀ m, L m 0 = 0) (l1 : L 0 1 = 1)
    (l2 : ∀ m j, j ≤ m + 1 → L (m + 1) (2 * j + 1) =
      L (m + 1) (2 * j) + ∑ i ∈ Finset.Icc (2 * j) (2 * m + 1), L m i)
    (l3 : ∀ m j, j ≤ m → L (m + 1) (2 * j + 2) =
      L (m + 1) (2 * j + 1) - ∑ i ∈ Finset.Icc 1 (2 * j), L m i) :
    ∀ m k, k ≤ 2 * m + 1 → K m k = L m k := by
  intro m
  induction m with
  | zero =>
    intro k hk
    have h : k = 0 ∨ k = 1 := by omega
    rcases h with rfl | rfl
    · rw [k0, l0]
    · rw [k1, l1]
  | succ m ih =>
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ihk =>
      intro hk
      rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
      · rcases j with _ | j
        · show K (m + 1) 0 = L (m + 1) 0
          rw [k0, l0]
        · have e : 2 * (j + 1) = 2 * j + 2 := by ring
          rw [e] at hk ⊢
          rw [k3 m j (by omega), l3 m j (by omega), ihk (2 * j + 1) (by omega) (by omega)]
          congr 1
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_Icc] at hi
          exact ih i (by omega)
      · rw [k2 m j (by omega), l2 m j (by omega), ihk (2 * j) (by omega) (by omega)]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_Icc] at hi
        exact ih i (by omega)

def rho (t c : ℕ) : ℤ :=
  if t % 2 = 0 then (if t < c then 1 else 0) else (if c ≤ t then 1 else 0)

def lp : List ℕ → Finset ℕ → ℤ
  | [], s => if s = ∅ then 1 else 0
  | t :: ts, s => ∑ c ∈ s, rho t c * lp ts (s.erase c)

theorem lp_swap (a b : ℕ) (l : List ℕ) (s : Finset ℕ) :
    lp (a :: b :: l) s = lp (b :: a :: l) s := by
  simp only [lp, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨x.2, x.1⟩) (fun x _ => ⟨x.2, x.1⟩) ?_ ?_
    (fun x _ => rfl) (fun x _ => rfl) ?_
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_erase] at hx ⊢
    exact ⟨hx.2.2, fun e => hx.2.1 e.symm, hx.1⟩
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_erase] at hx ⊢
    exact ⟨hx.2.2, fun e => hx.2.1 e.symm, hx.1⟩
  · intro x _
    try dsimp only
    rw [Finset.erase_right_comm]
    ring

theorem lp_perm {l1 l2 : List ℕ} (h : l1.Perm l2) : ∀ s, lp l1 s = lp l2 s := by
  induction h with
  | nil => intro s; rfl
  | cons x _ ih =>
    intro s
    simp only [lp]
    exact Finset.sum_congr rfl fun c _ => by rw [ih]
  | swap x y l => intro s; exact lp_swap y x l s
  | trans _ _ ih1 ih2 => intro s; rw [ih1, ih2]

theorem lp_zero (l : List ℕ) (s : Finset ℕ) (t : ℕ) (ht : t ∈ l)
    (h : ∀ c ∈ s, rho t c = 0) : lp l s = 0 := by
  rw [lp_perm (List.perm_cons_erase ht) s]
  simp only [lp]
  exact Finset.sum_eq_zero fun c hc => by rw [h c hc, zero_mul]

theorem lp_ins (t : ℕ) (l : List ℕ) (c : ℕ) (s : Finset ℕ) (hc : c ∉ s) :
    lp (t :: l) (insert c s) =
      rho t c * lp l s + ∑ x ∈ s, rho t x * lp l (insert c (s.erase x)) := by
  simp only [lp]
  rw [Finset.sum_insert hc, Finset.erase_insert hc]
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.erase_insert_of_ne]
  rintro rfl
  exact hc hx

theorem lp_exch (c d : ℕ) : ∀ (l : List ℕ), (∀ t ∈ l, rho t c = rho t d) →
    ∀ s : Finset ℕ, c ∉ s → d ∉ s → lp l (insert c s) = lp l (insert d s) := by
  intro l
  induction l with
  | nil => intro _ s _ _; simp [lp]
  | cons t ts ih =>
    intro h s hc hd
    rw [lp_ins t ts c s hc, lp_ins t ts d s hd, h t List.mem_cons_self]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ih (fun u hu => h u (List.mem_cons_of_mem _ hu)) (s.erase x)
      (fun e => hc (Finset.mem_of_mem_erase e)) (fun e => hd (Finset.mem_of_mem_erase e))]

theorem lp_diff (t : ℕ) (l : List ℕ) (c d : ℕ) (h : ∀ u ∈ l, rho u c = rho u d)
    (s : Finset ℕ) (hc : c ∉ s) (hd : d ∉ s) :
    lp (t :: l) (insert c s) - lp (t :: l) (insert d s) = (rho t c - rho t d) * lp l s := by
  have e : ∑ x ∈ s, rho t x * lp l (insert c (s.erase x)) =
      ∑ x ∈ s, rho t x * lp l (insert d (s.erase x)) :=
    Finset.sum_congr rfl fun x _ => by
      rw [lp_exch c d l h (s.erase x) (fun e => hc (Finset.mem_of_mem_erase e))
        (fun e => hd (Finset.mem_of_mem_erase e))]
  rw [lp_ins t l c s hc, lp_ins t l d s hd, e]
  ring

theorem lp_rel (f : ℕ → ℕ) (hf : Function.Injective f)
    (h : ∀ t c, rho (f t) (f c) = rho t c) :
    ∀ (l : List ℕ) (s : Finset ℕ), lp (l.map f) (s.image f) = lp l s := by
  intro l
  induction l with
  | nil => intro s; simp [lp]
  | cons t ts ih =>
    intro s
    rw [List.map_cons]
    simp only [lp]
    rw [Finset.sum_image (fun x _ y _ e => hf e)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [h, ← Finset.image_erase hf, ih]

def fp (p x : ℕ) : ℕ := if x ≤ p then x else x + 2

theorem fp_inj (p : ℕ) : Function.Injective (fp p) := by
  intro x y h
  unfold fp at h
  split_ifs at h <;> omega

theorem rho_fp (p t c : ℕ) : rho (fp p t) (fp p c) = rho t c := by
  unfold rho fp
  split_ifs <;> omega

theorem rho_fp2 (p c : ℕ) : rho (p + 2) (fp p c) = rho p c := by
  unfold rho fp
  split_ifs <;> omega

def T (m k : ℕ) : ℤ :=
  lp (List.range' 1 (2 * m + 2)) ((Finset.Icc 1 (2 * m + 3)).erase (k + 1))

theorem mem_rows (m t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ 2 * m + 2) :
    t ∈ List.range' 1 (2 * m + 2) := by
  first
    | (rw [List.mem_range'_1]; omega)
    | (simp [List.mem_range']; omega)

theorem T_zero (m : ℕ) : T m 0 = 0 := by
  refine lp_zero _ _ 1 (mem_rows m 1 (by omega) (by omega)) ?_
  intro c hc
  rw [Finset.mem_erase, Finset.mem_Icc] at hc
  unfold rho
  rw [if_neg (by norm_num), if_neg (by omega)]

theorem T_top (m : ℕ) : T m (2 * m + 2) = 0 := by
  refine lp_zero _ _ (2 * m + 2) (mem_rows m _ (by omega) (by omega)) ?_
  intro c hc
  rw [Finset.mem_erase, Finset.mem_Icc] at hc
  unfold rho
  rw [if_pos (by omega), if_neg (by omega)]

theorem T_one : T 0 1 = 1 := by
  first
    | decide
    | rfl
    | (simp [T, lp, rho]; done)

theorem mem_rows_iff (m t : ℕ) :
    t ∈ List.range' 1 (2 * m + 2) ↔ 1 ≤ t ∧ t ≤ 2 * m + 2 := by
  rw [List.mem_range'_1]; omega

theorem nd (n : ℕ) : (List.range' 1 n).Nodup := by
  first
    | exact List.nodup_range'
    | simp

theorem mem_map_fp (m p a : ℕ) :
    a ∈ (List.range' 1 (2 * m + 2)).map (fp p) ↔
      (1 ≤ a ∧ a ≤ p ∧ a ≤ 2 * m + 2) ∨ (p + 3 ≤ a ∧ a ≤ 2 * m + 4) := by
  rw [List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_rows_iff] at hx
    unfold fp
    split_ifs <;> omega
  · intro h
    by_cases ha : a ≤ p
    · exact ⟨a, (mem_rows_iff m a).2 (by omega), by unfold fp; rw [if_pos ha]⟩
    · exact ⟨a - 2, (mem_rows_iff m _).2 (by omega), by
        unfold fp; rw [if_neg (by omega)]; omega⟩

theorem mem_img_fp (m p a : ℕ) :
    a ∈ (Finset.Icc 1 (2 * m + 3)).image (fp p) ↔
      (1 ≤ a ∧ a ≤ p ∧ a ≤ 2 * m + 3) ∨ (p + 3 ≤ a ∧ a ≤ 2 * m + 5) := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Finset.mem_Icc] at hx
    unfold fp
    split_ifs <;> omega
  · intro h
    by_cases ha : a ≤ p
    · exact ⟨a, by rw [Finset.mem_Icc]; omega, by unfold fp; rw [if_pos ha]⟩
    · exact ⟨a - 2, by rw [Finset.mem_Icc]; omega, by
        unfold fp; rw [if_neg (by omega)]; omega⟩

theorem rows_perm (m p : ℕ) (hp : p ≤ 2 * m + 2) :
    (List.range' 1 (2 * (m + 1) + 2)).Perm
      ((p + 1) :: (p + 2) :: (List.range' 1 (2 * m + 2)).map (fp p)) := by
  have hnd : ((p + 1) :: (p + 2) :: (List.range' 1 (2 * m + 2)).map (fp p)).Nodup := by
    rw [List.nodup_cons, List.nodup_cons, List.mem_cons, mem_map_fp, mem_map_fp]
    exact ⟨by omega, by omega, List.Nodup.map (fp_inj p) (nd _)⟩
  rw [List.perm_ext_iff_of_nodup (nd _) hnd]
  intro a
  rw [mem_rows_iff (m + 1) a, List.mem_cons, List.mem_cons, mem_map_fp]
  omega

theorem cols_eq (m p : ℕ) (hp : p ≤ 2 * m + 2) :
    Finset.Icc 1 (2 * (m + 1) + 3) =
      insert (p + 1) (insert (p + 2) ((Finset.Icc 1 (2 * m + 3)).image (fp p))) := by
  ext a
  rw [Finset.mem_insert, Finset.mem_insert, mem_img_fp, Finset.mem_Icc]
  omega

theorem step (m p : ℕ) (hp : p ≤ 2 * m + 2) :
    T (m + 1) (p + 1) - T (m + 1) p =
      (rho (p + 1) (p + 1) - rho (p + 1) (p + 2)) *
        ∑ c ∈ Finset.Icc 1 (2 * m + 3), rho p c * T m (c - 1) := by
  have hC := cols_eq m p hp
  have h1 : p + 1 ∉ (Finset.Icc 1 (2 * m + 3)).image (fp p) := by
    rw [mem_img_fp]; omega
  have h2 : p + 2 ∉ (Finset.Icc 1 (2 * m + 3)).image (fp p) := by
    rw [mem_img_fp]; omega
  have e1 : (Finset.Icc 1 (2 * (m + 1) + 3)).erase (p + 2) =
      insert (p + 1) ((Finset.Icc 1 (2 * m + 3)).image (fp p)) := by
    rw [hC, Finset.erase_insert_of_ne (by omega), Finset.erase_insert h2]
  have e2 : (Finset.Icc 1 (2 * (m + 1) + 3)).erase (p + 1) =
      insert (p + 2) ((Finset.Icc 1 (2 * m + 3)).image (fp p)) := by
    rw [hC, Finset.erase_insert]
    rw [Finset.mem_insert, mem_img_fp]; omega
  have a1 : T (m + 1) (p + 1) = lp (List.range' 1 (2 * (m + 1) + 2))
      (insert (p + 1) ((Finset.Icc 1 (2 * m + 3)).image (fp p))) := by
    show lp _ ((Finset.Icc 1 (2 * (m + 1) + 3)).erase (p + 2)) = _
    rw [e1]
  have a2 : T (m + 1) p = lp (List.range' 1 (2 * (m + 1) + 2))
      (insert (p + 2) ((Finset.Icc 1 (2 * m + 3)).image (fp p))) := by
    show lp _ ((Finset.Icc 1 (2 * (m + 1) + 3)).erase (p + 1)) = _
    rw [e2]
  have hag : ∀ u ∈ (p + 2) :: (List.range' 1 (2 * m + 2)).map (fp p),
      rho u (p + 1) = rho u (p + 2) := by
    intro u hu
    have hne : u ≠ p + 1 := by
      rcases List.mem_cons.1 hu with rfl | h
      · omega
      · rw [mem_map_fp] at h; omega
    unfold rho
    split_ifs <;> omega
  rw [a1, a2, lp_perm (rows_perm m p hp), lp_perm (rows_perm m p hp),
    lp_diff _ _ _ _ hag _ h1 h2]
  congr 1
  simp only [lp]
  rw [Finset.sum_image (fun x _ y _ e => fp_inj p e)]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [rho_fp2, ← Finset.image_erase (fp_inj p), lp_rel (fp p) (fp_inj p) (rho_fp p)]
  rw [Finset.mem_Icc] at hc
  unfold T
  rw [Nat.sub_add_cancel hc.1]

theorem sum_shift (m : ℕ) (F : ℕ → ℤ) :
    ∑ c ∈ Finset.Icc 1 (2 * m + 3), F c * T m (c - 1) =
      ∑ i ∈ Finset.Icc 1 (2 * m + 1), F (i + 1) * T m i := by
  have e : ∑ i ∈ Finset.Icc 1 (2 * m + 1), F (i + 1) * T m i =
      ∑ c ∈ (Finset.Icc 1 (2 * m + 1)).image (fun i => i + 1), F c * T m (c - 1) := by
    rw [Finset.sum_image (fun x _ y _ h => by omega)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.add_sub_cancel]
  rw [e]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [Finset.mem_Icc] at hi ⊢
    omega
  · intro x hx hx'
    rw [Finset.mem_Icc] at hx
    have h : x = 1 ∨ x = 2 * m + 3 := by
      by_contra hcon
      exact hx' (Finset.mem_image.2 ⟨x - 1, by rw [Finset.mem_Icc]; omega, by omega⟩)
    rcases h with rfl | rfl
    · rw [show (1 : ℕ) - 1 = 0 from rfl, T_zero, mul_zero]
    · have e2 : 2 * m + 3 - 1 = 2 * m + 2 := by omega
      rw [e2, T_top, mul_zero]

theorem Tk2 (m j : ℕ) (hj : j ≤ m + 1) : T (m + 1) (2 * j + 1) =
    T (m + 1) (2 * j) + ∑ i ∈ Finset.Icc (2 * j) (2 * m + 1), T m i := by
  have h := step m (2 * j) (by omega)
  have hf : rho (2 * j + 1) (2 * j + 1) - rho (2 * j + 1) (2 * j + 2) = 1 := by
    unfold rho
    split_ifs <;> omega
  rw [hf, one_mul, sum_shift m (rho (2 * j))] at h
  have hA : ∑ i ∈ Finset.Icc 1 (2 * m + 1), rho (2 * j) (i + 1) * T m i =
      ∑ i ∈ (Finset.Icc 1 (2 * m + 1)).filter (fun i => 2 * j ≤ i), T m i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold rho
    split_ifs <;> first | omega | simp
  have hB : ∑ i ∈ (Finset.Icc 1 (2 * m + 1)).filter (fun i => 2 * j ≤ i), T m i =
      ∑ i ∈ Finset.Icc (2 * j) (2 * m + 1), T m i := by
    refine Finset.sum_subset ?_ ?_
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_Icc] at hx
      rw [Finset.mem_Icc]
      omega
    · intro x hx hx'
      rw [Finset.mem_Icc] at hx
      have h0 : x = 0 := by
        by_contra hcon
        exact hx' (by rw [Finset.mem_filter, Finset.mem_Icc]; omega)
      rw [h0, T_zero]
  rw [hA, hB] at h
  linarith

theorem Tk3 (m j : ℕ) (hj : j ≤ m) : T (m + 1) (2 * j + 2) =
    T (m + 1) (2 * j + 1) - ∑ i ∈ Finset.Icc 1 (2 * j), T m i := by
  have h : T (m + 1) (2 * j + 2) - T (m + 1) (2 * j + 1) =
      (rho (2 * j + 2) (2 * j + 2) - rho (2 * j + 2) (2 * j + 3)) *
        ∑ c ∈ Finset.Icc 1 (2 * m + 3), rho (2 * j + 1) c * T m (c - 1) :=
    step m (2 * j + 1) (by omega)
  have hf : rho (2 * j + 2) (2 * j + 2) - rho (2 * j + 2) (2 * j + 3) = -1 := by
    unfold rho
    split_ifs <;> omega
  rw [hf, sum_shift m (rho (2 * j + 1))] at h
  have hA : ∑ i ∈ Finset.Icc 1 (2 * m + 1), rho (2 * j + 1) (i + 1) * T m i =
      ∑ i ∈ (Finset.Icc 1 (2 * m + 1)).filter (fun i => i ≤ 2 * j), T m i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold rho
    split_ifs <;> first | omega | simp
  have hB : (Finset.Icc 1 (2 * m + 1)).filter (fun i => i ≤ 2 * j) = Finset.Icc 1 (2 * j) := by
    ext x
    rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]
    omega
  rw [hA, hB] at h
  linarith

theorem tableEq (K : ℕ → ℕ → ℤ)
    (k0 : ∀ m, K m 0 = 0) (k1 : K 0 1 = 1)
    (k2 : ∀ m j, j ≤ m + 1 → K (m + 1) (2 * j + 1) =
      K (m + 1) (2 * j) + ∑ i ∈ Finset.Icc (2 * j) (2 * m + 1), K m i)
    (k3 : ∀ m j, j ≤ m → K (m + 1) (2 * j + 2) =
      K (m + 1) (2 * j + 1) - ∑ i ∈ Finset.Icc 1 (2 * j), K m i) :
    ∀ m k, k ≤ 2 * m + 1 → K m k = T m k :=
  kuniq K T k0 k1 k2 k3 T_zero T_one Tk2 Tk3

theorem perm_lp : ∀ (n : ℕ) (t : Fin n → ℕ) (e : Fin n → ℕ), Function.Injective e →
    ∑ σ : Equiv.Perm (Fin n), ∏ i, rho (t i) (e (σ i)) =
      lp (List.ofFn t) (Finset.univ.image e) := by
  intro n
  induction n with
  | zero => intro t e _; simp [lp]
  | succ n ih =>
    intro t e he
    have L : ∑ σ : Equiv.Perm (Fin (n + 1)), ∏ i, rho (t i) (e (σ i)) =
        ∑ k : Fin (n + 1), ∑ τ : Equiv.Perm (Fin n),
          ∏ i, rho (t i) (e (Equiv.Perm.decomposeFin.symm (k, τ) i)) :=
      (Equiv.sum_comp Equiv.Perm.decomposeFin.symm
        (fun σ => ∏ i, rho (t i) (e (σ i)))).symm.trans (Fintype.sum_prod_type _)
    rw [L, List.ofFn_succ]
    simp only [lp]
    rw [Finset.sum_image (fun x _ y _ h => he h)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have key : ∀ τ : Equiv.Perm (Fin n),
        ∏ i, rho (t i) (e (Equiv.Perm.decomposeFin.symm (k, τ) i)) =
          rho (t 0) (e k) * ∏ i : Fin n, rho (t i.succ) (e (Equiv.swap 0 k (τ i).succ)) := by
      intro τ
      rw [Fin.prod_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Equiv.Perm.decomposeFin_symm_apply_succ]
    have hinj : Function.Injective (fun x : Fin n => e (Equiv.swap 0 k x.succ)) :=
      fun x y h => Fin.succ_injective _ ((Equiv.swap 0 k).injective (he h))
    have himg : Finset.univ.image (fun x : Fin n => e (Equiv.swap 0 k x.succ)) =
        (Finset.univ.image e).erase (e k) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨fun h => ?_, _, rfl⟩
        have h3 := congrArg (Equiv.swap 0 k) (he h)
        rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at h3
        exact Fin.succ_ne_zero i h3
      · rintro ⟨hne, y, rfl⟩
        have hy : Equiv.swap 0 k y ≠ 0 := by
          intro h0
          apply hne
          have h4 := congrArg (Equiv.swap 0 k) h0
          rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at h4
          rw [h4]
        obtain ⟨i, hi⟩ := Fin.exists_succ_eq.2 hy
        exact ⟨i, by rw [hi, Equiv.swap_apply_self]⟩
    rw [Finset.sum_congr rfl fun τ _ => key τ, ← Finset.mul_sum,
      ih (fun i => t i.succ) (fun x => e (Equiv.swap 0 k x.succ)) hinj, himg]

theorem div_help (a n q : ℤ) (h1 : q * n ≤ a) (h2 : a < q * n + n) : a / n = q := by
  have hn : 0 < n := by linarith
  have e : a = (a - q * n) + q * n := by ring
  rw [e, Int.add_mul_ediv_right _ _ (ne_of_gt hn),
    Int.ediv_eq_zero_of_lt (by linarith) (by linarith), zero_add]

def tt (m j : ℕ) : ℕ := if j ≤ m then 2 * (j + 1) else 2 * (j + 1) - (2 * m + 3)

def eps (m j : ℕ) : ℤ := if j ≤ m then -1 else 1

theorem entry (m : ℕ) (j k : Fin (2 * m + 3)) :
    M (2 * m + 3) j k = eps m j * rho (tt m j) (k + 1) := by
  have hj := j.isLt
  have hk := k.isLt
  unfold M eps tt rho
  simp only [Matrix.of_apply]
  split_ifs <;> (apply div_help <;> push_cast <;> omega)

theorem hsign (m : ℕ) : ∏ i : Fin (2 * m + 3), eps m i = (-1) ^ (m + 1) := by
  rw [Fin.prod_univ_eq_prod_range (eps m) (2 * m + 3)]
  simp only [eps]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  congr 1
  have h : (Finset.range (2 * m + 3)).filter (fun i => i ≤ m) = Finset.range (m + 1) := by
    ext x
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
    omega
  rw [h, Finset.card_range]

theorem himg (m : ℕ) : Finset.univ.image (fun k : Fin (2 * m + 3) => (k : ℕ) + 1) =
    Finset.Icc 1 (2 * m + 3) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc]
  constructor
  · rintro ⟨k, rfl⟩
    have := k.isLt
    omega
  · intro h
    exact ⟨⟨x - 1, by omega⟩, by show x - 1 + 1 = x; omega⟩

theorem hperm (m : ℕ) : (List.ofFn (fun i : Fin (2 * m + 3) => tt m i)).Perm
    ((2 * m + 3) :: List.range' 1 (2 * m + 2)) := by
  have hn1 : (List.ofFn (fun i : Fin (2 * m + 3) => tt m i)).Nodup := by
    refine List.nodup_ofFn.2 ?_
    intro x y h
    have := x.isLt
    have := y.isLt
    apply Fin.ext
    simp only [tt] at h
    split_ifs at h <;> omega
  have hn2 : ((2 * m + 3) :: List.range' 1 (2 * m + 2)).Nodup := by
    rw [List.nodup_cons, mem_rows_iff]
    exact ⟨by omega, nd _⟩
  rw [List.perm_ext_iff_of_nodup hn1 hn2]
  intro a
  rw [List.mem_cons, mem_rows_iff, List.mem_ofFn]
  try simp only [Set.mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    have := i.isLt
    unfold tt
    split_ifs <;> omega
  · intro h
    by_cases hp : a % 2 = 0
    · exact ⟨⟨a / 2 - 1, by omega⟩, by
        show tt m (a / 2 - 1) = a
        unfold tt
        rw [if_pos (by omega)]
        omega⟩
    · exact ⟨⟨(a + 2 * m + 1) / 2, by omega⟩, by
        show tt m ((a + 2 * m + 1) / 2) = a
        unfold tt
        rw [if_neg (by omega)]
        omega⟩

theorem permM (m : ℕ) : (M (2 * m + 3)).permanent =
    (-1) ^ (m + 1) * ∑ k ∈ Finset.Icc 1 (2 * m + 1), T m k := by
  rw [← Matrix.permanent_transpose]
  unfold Matrix.permanent
  have h1 : ∀ σ : Equiv.Perm (Fin (2 * m + 3)),
      ∏ i, (M (2 * m + 3)).transpose (σ i) i =
        (∏ i : Fin (2 * m + 3), eps m i) *
          ∏ i : Fin (2 * m + 3), rho (tt m i) ((σ i : ℕ) + 1) := by
    intro σ
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [Matrix.transpose_apply, entry]
  have hinj : Function.Injective (fun k : Fin (2 * m + 3) => (k : ℕ) + 1) :=
    fun x y h => Fin.ext (Nat.add_right_cancel h)
  rw [Finset.sum_congr rfl fun σ _ => h1 σ, ← Finset.mul_sum,
    perm_lp (2 * m + 3) (fun i => tt m i) (fun k => (k : ℕ) + 1) hinj, hsign, himg,
    lp_perm (hperm m)]
  congr 1
  simp only [lp]
  have e : ∀ c ∈ Finset.Icc 1 (2 * m + 3),
      rho (2 * m + 3) c * lp (List.range' 1 (2 * m + 2)) ((Finset.Icc 1 (2 * m + 3)).erase c) =
        rho (2 * m + 3) c * T m (c - 1) := by
    intro c hc
    rw [Finset.mem_Icc] at hc
    unfold T
    rw [Nat.sub_add_cancel hc.1]
  rw [Finset.sum_congr rfl e, sum_shift m (rho (2 * m + 3))]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_Icc] at hi
  unfold rho
  rw [if_neg (by omega), if_pos (by omega), one_mul]

theorem sol : OMA.R_oeis_a036968_R1.H1 := by
  intro K k0 k1 k2 k3 m
  rw [permM m]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  exact (tableEq K k0 k1 k2 k3 m k (by omega)).symm

-- ANCHOR

end Kre

theorem OMA.solution : OMA.R_oeis_a036968_R1.H1 := Kre.sol

