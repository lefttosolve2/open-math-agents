import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @theSoenke

/-! Flag-algebra SOS and random-cut certificate for `le7.H3`, checked on all 410 triangle-free graphs on `Fin 8`. -/

section Le7H3Proof
open Finset SimpleGraph
open scoped Classical
private noncomputable def bad24 (H : SimpleGraph (Fin 24)) (c : Fin 24 → Bool) : ℕ :=
 ∑ u : Fin 24, ∑ v : Fin 24, if H.Adj u v ∧ c u = c v then 1 else 0
private def wPair (a b : ℤ) : ℤ := a * b + (8 - a) * (8 - b)
private lemma wPair_symm (a b : ℤ) : wPair a b = wPair b a := by
 unfold wPair; ring
private lemma wPair_corner (a b : ℤ) (ha : a = 0 ∨ a = 8) (hb : b = 0 ∨ b = 8) :
   wPair a b = if (decide (a = 8)) = (decide (b = 8)) then 64 else 0 := by
 rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
private lemma wPair_affine (x y : ℤ) :
   8 * wPair x y = (8 - x) * wPair 0 y + x * wPair 8 y := by
 unfold wPair; ring
private noncomputable def cutQuad (H : SimpleGraph (Fin 24)) (p : Fin 24 → ℤ) : ℤ :=
 ∑ u : Fin 24, ∑ v : Fin 24, if H.Adj u v then wPair (p u) (p v) else 0
private lemma cutQuad_update_affine (H : SimpleGraph (Fin 24)) (p : Fin 24 → ℤ) (w : Fin 24) :
   8 * cutQuad H p =
     (8 - p w) * cutQuad H (Function.update p w 0) +
     p w * cutQuad H (Function.update p w 8) := by
 unfold cutQuad
 rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
 refine sum_congr rfl fun u _ => ?_
 rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
 refine sum_congr rfl fun v _ => ?_
 by_cases huv : H.Adj u v
 · have hne : u ≠ v := H.ne_of_adj huv
   simp only [huv, ↓reduceIte]
   by_cases hu : u = w
   · subst hu
     have hv : v ≠ u := hne.symm
     simp only [Function.update_self, Function.update_of_ne hv]
     exact wPair_affine (p u) (p v)
   · by_cases hv : v = w
     · subst hv
       simp only [Function.update_self, Function.update_of_ne hu]
       rw [wPair_symm (p u) (p v), wPair_symm (p u) 0, wPair_symm (p u) 8]
       exact wPair_affine (p v) (p u)
     · simp only [Function.update_of_ne hu, Function.update_of_ne hv]
       ring
 · simp [huv]
private lemma prob_cut_ge_aux (H : SimpleGraph (Fin 24))
   (hbad : ∀ c : Fin 24 → Bool, 48 ≤ bad24 H c) :
   ∀ k : ℕ, ∀ p : Fin 24 → ℤ,
     (∀ v : Fin 24, 0 ≤ p v ∧ p v ≤ 8) →
     (∀ v : Fin 24, k ≤ v.val → p v = 0 ∨ p v = 8) →
     64 * 48 ≤ cutQuad H p := by
 intro k
 induction k with
 | zero =>
   intro p _ h08
   let c : Fin 24 → Bool := fun v => decide (p v = 8)
   have hq : cutQuad H p = 64 * (bad24 H c : ℤ) := by
     unfold cutQuad bad24
     push_cast
     rw [mul_sum]
     refine sum_congr rfl fun u _ => ?_
     rw [mul_sum]
     refine sum_congr rfl fun v _ => ?_
     have hu := h08 u (Nat.zero_le _)
     have hv := h08 v (Nat.zero_le _)
     by_cases huv : H.Adj u v
     · simp only [huv, true_and, ↓reduceIte, c]
       rw [wPair_corner (p u) (p v) hu hv]
       split_ifs <;> norm_num
     · simp [huv]
   rw [hq]
   have hbc : (48 : ℤ) ≤ (bad24 H c : ℤ) := by exact_mod_cast hbad c
   linarith
 | succ k ih =>
   intro p hbd h08
   by_cases hk : k < 24
   · let w : Fin 24 := ⟨k, hk⟩
     have hbd0 : ∀ v : Fin 24, 0 ≤ Function.update p w 0 v ∧ Function.update p w 0 v ≤ 8 := by
       intro v; by_cases hv : v = w
       · subst hv; simp
       · simp [Function.update_of_ne hv, hbd v]
     have hbd8 : ∀ v : Fin 24, 0 ≤ Function.update p w 8 v ∧ Function.update p w 8 v ≤ 8 := by
       intro v; by_cases hv : v = w
       · subst hv; simp
       · simp [Function.update_of_ne hv, hbd v]
     have h08_0 : ∀ v : Fin 24, k ≤ v.val →
         Function.update p w 0 v = 0 ∨ Function.update p w 0 v = 8 := by
       intro v hv
       by_cases hvw : v = w
       · subst hvw; simp
       · rw [Function.update_of_ne hvw]
         exact h08 v (by have : v.val ≠ k := fun h => hvw (Fin.ext h); omega)
     have h08_8 : ∀ v : Fin 24, k ≤ v.val →
         Function.update p w 8 v = 0 ∨ Function.update p w 8 v = 8 := by
       intro v hv
       by_cases hvw : v = w
       · subst hvw; simp
       · rw [Function.update_of_ne hvw]
         exact h08 v (by have : v.val ≠ k := fun h => hvw (Fin.ext h); omega)
     have hq0 := ih (Function.update p w 0) hbd0 h08_0
     have hq8 := ih (Function.update p w 8) hbd8 h08_8
     have haff := cutQuad_update_affine H p w
     have hw0 : 0 ≤ p w := (hbd w).1
     have hw8 : 0 ≤ 8 - p w := by linarith [(hbd w).2]
     have h1 : (8 - p w) * (64 * 48) ≤ (8 - p w) * cutQuad H (Function.update p w 0) :=
       mul_le_mul_of_nonneg_left hq0 hw8
     have h2 : p w * (64 * 48) ≤ p w * cutQuad H (Function.update p w 8) :=
       mul_le_mul_of_nonneg_left hq8 hw0
     linarith
   · exact ih p hbd (fun v hv => h08 v (by omega))
private lemma prob_cut_ge (H : SimpleGraph (Fin 24))
   (hbad : ∀ c : Fin 24 → Bool, 48 ≤ bad24 H c)
   (p : Fin 24 → ℤ) (hbd : ∀ v : Fin 24, 0 ≤ p v ∧ p v ≤ 8) :
   64 * 48 ≤ cutQuad H p :=
 prob_cut_ge_aux H hbad 24 p hbd (fun v hv => by omega)
private noncomputable def embSplitEquiv {N : ℕ} (m : ℕ) :
   (Fin (m + 1) ↪ Fin N) ≃
     (f : Fin m ↪ Fin N) × {x : Fin N // x ∉ Finset.univ.image f} where
 toFun g :=
   ⟨Fin.castSuccEmb.trans g,
    ⟨g (Fin.last m), by
      intro hx
      rcases mem_image.1 hx with ⟨i, _, hi⟩
      exact Fin.castSucc_ne_last i (g.injective hi)⟩⟩
 invFun p :=
   ⟨fun i => if h : i.val < m then p.1 ⟨i.val, h⟩ else p.2.1, by
     intro a b hab
     by_cases ha : a.val < m <;> by_cases hb : b.val < m
     · simp only [ha, hb, ↓reduceDIte] at hab
       have h' : (⟨a.val, ha⟩ : Fin m) = ⟨b.val, hb⟩ := p.1.injective hab
       exact Fin.ext (Fin.mk.inj h')
     · simp only [ha, hb, ↓reduceDIte] at hab
       exact absurd (mem_image.2 ⟨⟨a.val, ha⟩, mem_univ _, hab⟩) p.2.2
     · simp only [ha, hb, ↓reduceDIte] at hab
       exact absurd (mem_image.2 ⟨⟨b.val, hb⟩, mem_univ _, hab.symm⟩) p.2.2
     · have ha' := a.isLt; have hb' := b.isLt; exact Fin.ext (by omega)⟩
 left_inv g := by
   ext i
   by_cases hi : i.val < m
   · simp [hi]
   · have hi' := i.isLt
     have hlast : i = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega)
     simp [hlast]
 right_inv p := by
   rcases p with ⟨f, ⟨x, hx⟩⟩
   refine Sigma.ext ?_ ?_
   · ext i; simp [i.isLt]
   · refine Subtype.heq_iff_coe_eq (fun y => ?_) |>.2 ?_
     · simp only [mem_image, mem_univ, true_and]
       refine not_congr ⟨?_, ?_⟩
       · rintro ⟨i, hi⟩; exact ⟨i, by simpa [i.isLt] using hi⟩
       · rintro ⟨i, hi⟩; exact ⟨i, by simpa [i.isLt] using hi⟩
     · simp
private lemma sum_emb_step {N m : ℕ} (_hm : m ≤ N) (F : (Fin m ↪ Fin N) → ℤ) :
   (∑ g : Fin (m + 1) ↪ Fin N, F (Fin.castSuccEmb.trans g)) =
     ((N - m : ℕ) : ℤ) * ∑ f : Fin m ↪ Fin N, F f := by
 have heq : (∑ g : Fin (m + 1) ↪ Fin N, F (Fin.castSuccEmb.trans g)) =
     ∑ p : (f : Fin m ↪ Fin N) × {x : Fin N // x ∉ Finset.univ.image f}, F p.1 :=
   Fintype.sum_equiv (embSplitEquiv m) _ (fun p => F p.1) (fun _ => rfl)
 rw [heq, Fintype.sum_sigma, mul_sum]
 refine sum_congr rfl fun f _ => ?_
 change (∑ _ : {x : Fin N // x ∉ Finset.univ.image f}, F f) = ((N - m : ℕ) : ℤ) * F f
 rw [sum_const, nsmul_eq_mul]
 congr 1
 have hcard : Fintype.card {x : Fin N // x ∉ Finset.univ.image f} = N - m := by
   rw [Fintype.card_subtype_compl, Fintype.card_coe, card_image_of_injective _ f.injective,
     card_univ, Fintype.card_fin, Fintype.card_fin]
 rw [card_univ, hcard]
private lemma sum_emb_extend {N m n : ℕ} (hmn : m ≤ n) (hn : n ≤ N)
   (F : (Fin m ↪ Fin N) → ℤ) :
   (∑ g : Fin n ↪ Fin N, F ((Fin.castLEEmb hmn).trans g)) =
     ((Nat.descFactorial (N - m) (n - m) : ℕ) : ℤ) * ∑ f : Fin m ↪ Fin N, F f := by
 induction n with
 | zero =>
   have hm0 : m = 0 := by omega
   subst hm0
   simp only [Nat.sub_self, Nat.descFactorial_zero, Nat.cast_one, one_mul]
   refine sum_congr rfl fun g _ => ?_
   congr 1
 | succ k ih =>
   by_cases hmk : m = k + 1
   · subst hmk
     simp only [Nat.sub_self, Nat.descFactorial_zero, Nat.cast_one, one_mul]
     refine sum_congr rfl fun g _ => ?_
     congr 1
   · have hle : m ≤ k := by omega
     have hcomp : ∀ g : Fin (k + 1) ↪ Fin N,
         (Fin.castLEEmb hmn).trans g =
           (Fin.castLEEmb hle).trans (Fin.castSuccEmb.trans g) := by
       intro g; ext i; rfl
     simp_rw [hcomp]
     rw [sum_emb_step (by omega) (fun f => F ((Fin.castLEEmb hle).trans f)),
       ih hle (by omega), ← mul_assoc]
     congr 1
     have hsub : k + 1 - m = (k - m) + 1 := by omega
     rw [hsub, Nat.descFactorial_succ]
     have hN : N - m - (k - m) = N - k := by omega
     rw [hN]
     push_cast; ring
private lemma sum_emb_symm (H : SimpleGraph (Fin 24)) (F : SimpleGraph (Fin 8) → ℤ) :
   (∑ g : Fin 8 ↪ Fin 24, ∑ σ : Equiv.Perm (Fin 8), F ((H.comap g).comap σ)) =
     40320 * ∑ g : Fin 8 ↪ Fin 24, F (H.comap g) := by
 rw [Finset.sum_comm]
 have hterm : ∀ σ : Equiv.Perm (Fin 8),
     (∑ g : Fin 8 ↪ Fin 24, F ((H.comap g).comap σ)) =
       ∑ g : Fin 8 ↪ Fin 24, F (H.comap g) := by
   intro σ
   let e : (Fin 8 ↪ Fin 24) ≃ (Fin 8 ↪ Fin 24) :=
     { toFun := fun g => σ.toEmbedding.trans g
       invFun := fun g => σ.symm.toEmbedding.trans g
       left_inv := fun g => by ext i; simp
       right_inv := fun g => by ext i; simp }
   exact Fintype.sum_equiv e _ _ (fun _ => rfl)
 simp_rw [hterm, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
 norm_num
private noncomputable def F_elo (G : SimpleGraph (Fin 8)) : ℤ :=
 276 * (∑ i : Fin 8, ∑ j : Fin 8, if G.Adj i j then (1 : ℤ) else 0) - 5320
private lemma F_elo_comp_perm (G : SimpleGraph (Fin 8)) (σ : Equiv.Perm (Fin 8)) :
   F_elo (G.comap σ) = F_elo G := by
 unfold F_elo
 congr 2
 rw [Fintype.sum_equiv σ _ (fun i => ∑ j : Fin 8, if G.Adj i j then (1 : ℤ) else 0) (fun i => ?_)]
 exact Fintype.sum_equiv σ _ _ (fun _ => rfl)
private lemma sum_elo_nonneg (H : SimpleGraph (Fin 24)) (he : 95 ≤ H.edgeFinset.card) :
   0 ≤ ∑ g : Fin 8 ↪ Fin 24, F_elo (H.comap g) := by
 unfold F_elo
 simp only [comap_adj]
 rw [sum_sub_distrib, ← mul_sum]
 have hedge : (∑ g : Fin 8 ↪ Fin 24,
     ∑ i : Fin 8, ∑ j : Fin 8, if H.Adj (g i) (g j) then (1 : ℤ) else 0) =
     56 * (Nat.descFactorial 22 6 : ℤ) * (2 * (H.edgeFinset.card : ℤ)) := by
   rw [Finset.sum_comm]
   have h1 : ∀ i : Fin 8, (∑ g : Fin 8 ↪ Fin 24, ∑ j : Fin 8, if H.Adj (g i) (g j) then (1 : ℤ) else 0) =
       ∑ j : Fin 8, ∑ g : Fin 8 ↪ Fin 24, if H.Adj (g i) (g j) then (1 : ℤ) else 0 :=
     fun _ => Finset.sum_comm
   simp_rw [h1]
   have hpair : ∀ i j : Fin 8,
       (∑ g : Fin 8 ↪ Fin 24, if H.Adj (g i) (g j) then (1 : ℤ) else 0) =
         if i = j then 0 else (Nat.descFactorial 22 6 : ℤ) * (2 * (H.edgeFinset.card : ℤ)) := by
     intro i j
     by_cases hij : i = j
     · subst hij; simp
     · simp only [hij, ↓reduceIte]
       obtain ⟨σ, hσ0, hσ1⟩ : ∃ σ : Equiv.Perm (Fin 8), σ 0 = i ∧ σ 1 = j := by
         let σ1 := Equiv.swap (0 : Fin 8) i
         have hne : σ1.symm j ≠ 0 := by
           intro h; apply hij; have := congrArg σ1 h; simp [σ1] at this; exact this.symm
         let σ2 := Equiv.swap (1 : Fin 8) (σ1.symm j)
         refine ⟨σ2.trans σ1, ?_, ?_⟩
         · have h20 : σ2 0 = 0 :=
             Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 8) ≠ 1) hne.symm
           simp [Equiv.trans_apply, h20, σ1]
         · simp [Equiv.trans_apply, σ2]
       let permEmb : (Fin 8 ↪ Fin 24) ≃ (Fin 8 ↪ Fin 24) :=
         { toFun := fun g => σ.toEmbedding.trans g
           invFun := fun g => σ.symm.toEmbedding.trans g
           left_inv := fun g => by ext a; simp
           right_inv := fun g => by ext a; simp }
       have hstep : (∑ g : Fin 8 ↪ Fin 24, if H.Adj (g i) (g j) then (1 : ℤ) else 0) =
           ∑ g : Fin 8 ↪ Fin 24, if H.Adj (g 0) (g 1) then (1 : ℤ) else 0 := by
         refine Fintype.sum_equiv permEmb _ _ fun g => ?_
         simp [permEmb, hσ0, hσ1]
       rw [hstep]
       have hext := sum_emb_extend (N := 24) (m := 2) (n := 8) (by decide) (by decide)
         (fun f : Fin 2 ↪ Fin 24 => if H.Adj (f 0) (f 1) then (1 : ℤ) else 0)
       have hcast0 : Fin.castLE (by decide : 2 ≤ 8) (0 : Fin 2) = (0 : Fin 8) := rfl
       have hcast1 : Fin.castLE (by decide : 2 ≤ 8) (1 : Fin 2) = (1 : Fin 8) := rfl
       simp only [Function.Embedding.trans_apply, Fin.castLEEmb_apply, hcast0, hcast1] at hext
       rw [hext]
       congr 1
       have hsum2 : (∑ f : Fin 2 ↪ Fin 24, if H.Adj (f 0) (f 1) then (1 : ℤ) else 0) =
           ∑ u : Fin 24, ∑ v : Fin 24, if H.Adj u v then (1 : ℤ) else 0 := by
         have hs := Fintype.sum_equiv (embSplitEquiv (N := 24) 1)
           (fun f : Fin 2 ↪ Fin 24 => if H.Adj (f 0) (f 1) then (1 : ℤ) else 0)
           (fun p => if H.Adj (p.1 0) p.2.1 then (1 : ℤ) else 0) (fun _ => rfl)
         rw [hs, Fintype.sum_sigma]
         let e1 : (Fin 1 ↪ Fin 24) ≃ Fin 24 :=
           { toFun := fun f => f 0
             invFun := fun u => ⟨fun _ => u, fun a b _ => Subsingleton.elim a b⟩
             left_inv := fun f => by ext a; rw [Subsingleton.elim a 0]; rfl
             right_inv := fun _ => rfl }
         have hs1 : (∑ f : Fin 1 ↪ Fin 24,
             ∑ x : {x : Fin 24 // x ∉ Finset.univ.image f},
               if H.Adj (f 0) x.1 then (1 : ℤ) else 0) =
             ∑ u : Fin 24, ∑ x : {x : Fin 24 // x ∉ ({u} : Finset (Fin 24))},
               if H.Adj u x.1 then (1 : ℤ) else 0 := by
           refine Fintype.sum_equiv e1 _ _ fun f => ?_
           refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun x => ?_) _ _ (fun _ => rfl)
           have himg : Finset.univ.image f = {f 0} := by
             ext y; simp only [mem_image, mem_univ, true_and, mem_singleton]
             exact ⟨fun ⟨a, ha⟩ => by rw [Subsingleton.elim a 0] at ha; exact ha.symm,
               fun hy => ⟨0, hy.symm⟩⟩
           simp [e1]
         rw [hs1]
         refine sum_congr rfl fun u _ => ?_
         have hadd := Fintype.sum_subtype_add_sum_subtype
           (p := fun x : Fin 24 => x ∉ ({u} : Finset (Fin 24)))
           (fun x : Fin 24 => if H.Adj u x then (1 : ℤ) else 0)
         have hself : (∑ x : {x : Fin 24 // ¬ x ∉ ({u} : Finset (Fin 24))},
             if H.Adj u x.1 then (1 : ℤ) else 0) = 0 := by
           refine sum_eq_zero fun x _ => ?_
           have hx : x.1 = u := by simpa using x.2
           simp [hx]
         linarith
       rw [hsum2]
       have hdeg : (∑ u : Fin 24, ∑ v : Fin 24, if H.Adj u v then (1 : ℕ) else 0) =
           2 * H.edgeFinset.card := by
         rw [← H.sum_degrees_eq_twice_card_edges]
         refine sum_congr rfl fun u _ => ?_
         rw [← H.card_neighborFinset_eq_degree, Finset.sum_boole, Nat.cast_id]
         congr 1; ext v; simp [H.mem_neighborFinset]
       exact_mod_cast hdeg
   simp_rw [hpair]
   have hc : (∑ i : Fin 8, ∑ j : Fin 8, if i = j then (0 : ℤ) else 1) = 56 := by decide
   have hfact : ∀ c : ℤ, (∑ i : Fin 8, ∑ j : Fin 8, if i = j then (0 : ℤ) else c) = 56 * c := by
     intro c
     have : (∑ i : Fin 8, ∑ j : Fin 8, if i = j then (0 : ℤ) else c) =
         (∑ i : Fin 8, ∑ j : Fin 8, if i = j then (0 : ℤ) else 1) * c := by
       rw [sum_mul]; refine sum_congr rfl fun i _ => ?_
       rw [sum_mul]; refine sum_congr rfl fun j _ => ?_; split_ifs <;> ring
     rw [this, hc]
   rw [hfact]; ring
 rw [hedge, sum_const, card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
   nsmul_eq_mul]
 have h24 : (Nat.descFactorial 24 8 : ℤ) = 552 * (Nat.descFactorial 22 6 : ℤ) := by decide
 rw [h24]
 have hpos : (0 : ℤ) ≤ (Nat.descFactorial 22 6 : ℤ) := by positivity
 have h95 : (95 : ℤ) ≤ (H.edgeFinset.card : ℤ) := by exact_mod_cast he
 nlinarith
private noncomputable def emb8Split6 {N : ℕ} :
   (Fin 8 ↪ Fin N) ≃
     (r : Fin 6 ↪ Fin N) × (x : {x : Fin N // x ∉ Finset.univ.image r}) ×
       {y : Fin N // y ∈ ((Finset.univ.image r)ᶜ).erase x.1} where
 toFun g :=
   ⟨(Fin.castLEEmb (by decide : 6 ≤ 8)).trans g,
    ⟨g 6, by
      intro hx; rcases mem_image.1 hx with ⟨i, _, hi⟩
      have hi6 := i.isLt
      have := congrArg Fin.val (g.injective hi)
      simp only [Fin.castLEEmb_apply, Fin.val_castLE] at this
      omega⟩,
    ⟨g 7, by
      refine mem_erase.2 ⟨fun h => absurd (congrArg Fin.val (g.injective h)) (by decide),
        mem_compl.2 fun hx => ?_⟩
      rcases mem_image.1 hx with ⟨i, _, hi⟩
      have hi6 := i.isLt
      have := congrArg Fin.val (g.injective hi)
      simp only [Fin.castLEEmb_apply, Fin.val_castLE] at this
      omega⟩⟩
 invFun p :=
   ⟨fun i => if h : i.val < 6 then p.1 ⟨i.val, h⟩ else if i.val = 6 then p.2.1.1 else p.2.2.1, by
     intro a b hab
     have ha8 := a.isLt; have hb8 := b.isLt
     have hy_ne : p.2.2.1 ≠ p.2.1.1 := (mem_erase.1 p.2.2.2).1
     have hy_nr : p.2.2.1 ∉ Finset.univ.image p.1 := mem_compl.1 (mem_erase.1 p.2.2.2).2
     by_cases ha6 : a.val < 6 <;> by_cases hb6 : b.val < 6
     · simp only [ha6, hb6, ↓reduceDIte] at hab
       have h' : (⟨a.val, ha6⟩ : Fin 6) = ⟨b.val, hb6⟩ := p.1.injective hab
       exact Fin.ext (Fin.mk.inj h')
     · simp only [ha6, hb6, ↓reduceDIte] at hab
       split_ifs at hab
       · exact absurd (mem_image.2 ⟨⟨a.val, ha6⟩, mem_univ _, hab⟩) p.2.1.2
       · exact absurd (mem_image.2 ⟨⟨a.val, ha6⟩, mem_univ _, hab⟩) hy_nr
     · simp only [ha6, hb6, ↓reduceDIte] at hab
       split_ifs at hab
       · exact absurd (mem_image.2 ⟨⟨b.val, hb6⟩, mem_univ _, hab.symm⟩) p.2.1.2
       · exact absurd (mem_image.2 ⟨⟨b.val, hb6⟩, mem_univ _, hab.symm⟩) hy_nr
     · simp only [ha6, hb6, ↓reduceDIte] at hab
       by_cases hae : a.val = 6 <;> by_cases hbe : b.val = 6
       · exact Fin.ext (by omega)
       · simp only [hae, hbe, ↓reduceIte] at hab; exact absurd hab.symm hy_ne
       · simp only [hae, hbe, ↓reduceIte] at hab; exact absurd hab hy_ne
       · exact Fin.ext (by omega)⟩
 left_inv g := by
   ext i
   have hi8 := i.isLt
   by_cases hi6 : i.val < 6
   · simp [hi6]
   · by_cases hi6e : i.val = 6
     · have : i = 6 := Fin.ext hi6e
       simp [this]
     · have : i = 7 := Fin.ext (by omega)
       simp [this]
 right_inv p := by
   rcases p with ⟨r, ⟨x, hx⟩, ⟨y, hy⟩⟩
   refine Sigma.ext ?_ ?_
   · ext i; simp [i.isLt]
   · refine heq_of_eq (Sigma.ext ?_ ?_)
     · ext; simp
     · refine heq_of_eq ?_; ext; simp
private lemma emb8Split6_symm_i {N : ℕ} (r : Fin 6 ↪ Fin N)
   (x : {x : Fin N // x ∉ Finset.univ.image r})
   (y : {y : Fin N // y ∈ ((Finset.univ.image r)ᶜ).erase x.1}) (i : Fin 6) :
   (emb8Split6.symm ⟨r, x, y⟩) ⟨i.val, by omega⟩ = r i := by
 simp [emb8Split6, i.isLt]
private lemma emb8Split6_symm_6 {N : ℕ} (r : Fin 6 ↪ Fin N)
   (x : {x : Fin N // x ∉ Finset.univ.image r})
   (y : {y : Fin N // y ∈ ((Finset.univ.image r)ᶜ).erase x.1}) :
   (emb8Split6.symm ⟨r, x, y⟩) 6 = x.1 := by
 simp [emb8Split6]
private lemma emb8Split6_symm_7 {N : ℕ} (r : Fin 6 ↪ Fin N)
   (x : {x : Fin N // x ∉ Finset.univ.image r})
   (y : {y : Fin N // y ∈ ((Finset.univ.image r)ᶜ).erase x.1}) :
   (emb8Split6.symm ⟨r, x, y⟩) 7 = y.1 := by
 simp [emb8Split6]
private def matchesR (G : SimpleGraph (Fin 8)) (R : SimpleGraph (Fin 6)) : Prop :=
 ∀ i j : Fin 6, G.Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ↔ R.Adj i j
private noncomputable def mask6 (G : SimpleGraph (Fin 8)) (v : Fin 8) : Fin 6 → Bool :=
 fun i => decide (G.Adj v ⟨i.val, by omega⟩)
private noncomputable def F_cut6 (R : SimpleGraph (Fin 6)) (P : Fin 6 → ℤ)
   (P_out : (Fin 6 → Bool) → ℤ) (G : SimpleGraph (Fin 8)) : ℤ :=
 if matchesR G R then
   (if G.Adj 6 7 then 306 * wPair (P_out (mask6 G 6)) (P_out (mask6 G 7)) else 0) +
   (∑ i : Fin 6, if G.Adj ⟨i.val, by omega⟩ 6 then 36 * wPair (P i) (P_out (mask6 G 6)) else 0) +
   (∑ i : Fin 6, ∑ j : Fin 6, if R.Adj i j then wPair (P i) (P j) else 0) - 64 * 48
 else 0
private lemma sum_cut6_nonneg (H : SimpleGraph (Fin 24))
   (hbad : ∀ c : Fin 24 → Bool, 48 ≤ bad24 H c)
   (R : SimpleGraph (Fin 6)) (P : Fin 6 → ℤ) (P_out : (Fin 6 → Bool) → ℤ)
   (hP : ∀ i : Fin 6, 0 ≤ P i ∧ P i ≤ 8)
   (hPo : ∀ m : Fin 6 → Bool, 0 ≤ P_out m ∧ P_out m ≤ 8) :
   0 ≤ ∑ g : Fin 8 ↪ Fin 24, F_cut6 R P P_out (H.comap g) := by
 have hsp := Fintype.sum_equiv (emb8Split6 (N := 24))
   (fun g : Fin 8 ↪ Fin 24 => F_cut6 R P P_out (H.comap g))
   (fun q => F_cut6 R P P_out (H.comap (emb8Split6.symm q)))
   (fun g => by simp)
 rw [hsp, Fintype.sum_sigma]
 refine sum_nonneg fun r _ => ?_
 rw [Fintype.sum_sigma]
 by_cases hR : ∀ i j : Fin 6, H.Adj (r i) (r j) ↔ R.Adj i j
 · let p : Fin 24 → ℤ := fun v =>
     if h : ∃ i : Fin 6, r i = v then P h.choose else P_out (fun i => decide (H.Adj v (r i)))
   have hp_r : ∀ i : Fin 6, p (r i) = P i := by
     intro i
     have hex : ∃ j : Fin 6, r j = r i := ⟨i, rfl⟩
     simp only [p, hex, ↓reduceDIte]
     congr 1; exact r.injective hex.choose_spec
   have hp_out : ∀ v : Fin 24, v ∉ Finset.univ.image r →
       p v = P_out (fun i => decide (H.Adj v (r i))) := by
     intro v hv
     have hnex : ¬ ∃ i : Fin 6, r i = v := fun ⟨i, hi⟩ => hv (mem_image.2 ⟨i, mem_univ _, hi⟩)
     simp only [p, hnex, ↓reduceDIte]
   have hp_bd : ∀ v : Fin 24, 0 ≤ p v ∧ p v ≤ 8 := by
     intro v; by_cases hv : ∃ i : Fin 6, r i = v
     · simp only [p, hv, ↓reduceDIte]; exact hP _
     · simp only [p, hv, ↓reduceDIte]; exact hPo _
   have hq := prob_cut_ge H hbad p hp_bd
   have hinner : ∀ (x : {x : Fin 24 // x ∉ Finset.univ.image r})
       (y : {y : Fin 24 // y ∈ ((Finset.univ.image r)ᶜ).erase x.1}),
       F_cut6 R P P_out (H.comap (emb8Split6.symm ⟨r, x, y⟩)) =
         (if H.Adj x.1 y.1 then 306 * wPair (p x.1) (p y.1) else 0) +
         (∑ i : Fin 6, if H.Adj (r i) x.1 then 36 * wPair (p (r i)) (p x.1) else 0) +
         ((∑ i : Fin 6, ∑ j : Fin 6, if H.Adj (r i) (r j) then wPair (p (r i)) (p (r j)) else 0) - 64 * 48) := by
     intro x y
     have hy_nr : y.1 ∉ Finset.univ.image r := mem_compl.1 (mem_erase.1 y.2).2
     have hmR : matchesR (H.comap (emb8Split6.symm ⟨r, x, y⟩)) R := by
       intro i j; simp only [comap_adj, emb8Split6_symm_i]; exact hR i j
     have hm6 : mask6 (H.comap (emb8Split6.symm ⟨r, x, y⟩)) 6 = fun i => decide (H.Adj x.1 (r i)) := by
       ext i; simp only [mask6, comap_adj, emb8Split6_symm_6, emb8Split6_symm_i]
     have hm7 : mask6 (H.comap (emb8Split6.symm ⟨r, x, y⟩)) 7 = fun i => decide (H.Adj y.1 (r i)) := by
       ext i; simp only [mask6, comap_adj, emb8Split6_symm_7, emb8Split6_symm_i]
     unfold F_cut6
     simp only [hmR, ↓reduceIte, comap_adj, emb8Split6_symm_6, emb8Split6_symm_7, emb8Split6_symm_i,
       hm6, hm7]
     rw [← hp_out x.1 x.2, ← hp_out y.1 hy_nr]
     have hmid : (∑ i : Fin 6, if H.Adj (r i) x.1 then 36 * wPair (P i) (p x.1) else 0) =
         ∑ i : Fin 6, if H.Adj (r i) x.1 then 36 * wPair (p (r i)) (p x.1) else 0 :=
       sum_congr rfl fun i _ => by rw [hp_r i]
     have hrr : (∑ i : Fin 6, ∑ j : Fin 6, if R.Adj i j then wPair (P i) (P j) else 0) =
         ∑ i : Fin 6, ∑ j : Fin 6, if H.Adj (r i) (r j) then wPair (p (r i)) (p (r j)) else 0 :=
       sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hp_r i, hp_r j, ← hR i j]
     rw [hmid, hrr]; ring
   have hcard_r : (Finset.univ.image r).card = 6 := by
     rw [card_image_of_injective _ r.injective, card_univ, Fintype.card_fin]
   have hcard_rc : ((Finset.univ.image r)ᶜ).card = 18 := by
     rw [card_compl, Fintype.card_fin, hcard_r]
   have hcard_x : Fintype.card {x : Fin 24 // x ∉ Finset.univ.image r} = 18 := by
     rw [Fintype.card_subtype_compl, Fintype.card_coe, hcard_r, Fintype.card_fin]
   have hcard_y : ∀ x : {x : Fin 24 // x ∉ Finset.univ.image r},
       Fintype.card {y : Fin 24 // y ∈ ((Finset.univ.image r)ᶜ).erase x.1} = 17 := by
     intro x
     rw [Fintype.card_coe, card_erase_of_mem (mem_compl.2 x.2), hcard_rc]
   have hrew : (∑ x : {x : Fin 24 // x ∉ Finset.univ.image r},
       ∑ y : {y : Fin 24 // y ∈ ((Finset.univ.image r)ᶜ).erase x.1},
         F_cut6 R P P_out (H.comap (emb8Split6.symm ⟨r, x, y⟩))) =
       (∑ x : {x : Fin 24 // x ∉ Finset.univ.image r},
         ∑ y : {y : Fin 24 // y ∈ ((Finset.univ.image r)ᶜ).erase x.1},
           if H.Adj x.1 y.1 then 306 * wPair (p x.1) (p y.1) else 0) +
       (∑ x : {x : Fin 24 // x ∉ Finset.univ.image r},
         ∑ y : {y : Fin 24 // y ∈ ((Finset.univ.image r)ᶜ).erase x.1},
           ∑ i : Fin 6, if H.Adj (r i) x.1 then 36 * wPair (p (r i)) (p x.1) else 0) +
       (∑ x : {x : Fin 24 // x ∉ Finset.univ.image r},
         ∑ y : {y : Fin 24 // y ∈ ((Finset.univ.image r)ᶜ).erase x.1},
           ((∑ i : Fin 6, ∑ j : Fin 6, if H.Adj (r i) (r j) then wPair (p (r i)) (p (r j)) else 0) - 64 * 48)) := by
     simp_rw [hinner, sum_add_distrib]
   rw [hrew]
   have hp1 : (∑ x : {x : Fin 24 // x ∉ Finset.univ.image r},
       ∑ y : {y : Fin 24 // y ∈ ((Finset.univ.image r)ᶜ).erase x.1},
         if H.Adj x.1 y.1 then 306 * wPair (p x.1) (p y.1) else 0) =
       306 * ∑ x ∈ (Finset.univ.image r)ᶜ, ∑ y ∈ (Finset.univ.image r)ᶜ,
         if H.Adj x y then wPair (p x) (p y) else 0 := by
     rw [mul_sum, ← Finset.sum_coe_sort (s := (Finset.univ.image r)ᶜ)]
     refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun x => by simp) _ _ fun x => ?_
     have hy_sum : (∑ y : {y : Fin 24 // y ∈ ((Finset.univ.image r)ᶜ).erase x.1},
         if H.Adj x.1 y.1 then 306 * wPair (p x.1) (p y.1) else 0) =
         ∑ y ∈ ((Finset.univ.image r)ᶜ).erase x.1,
           if H.Adj x.1 y then 306 * wPair (p x.1) (p y) else 0 := by
       rw [← Finset.sum_attach (((Finset.univ.image r)ᶜ).erase x.1)
         (fun y : Fin 24 => if H.Adj x.1 y then 306 * wPair (p x.1) (p y) else 0)]
       refine Finset.sum_congr ?_ (fun _ _ => rfl)
       ext y; simp
     rw [hy_sum, Finset.sum_erase_eq_sub (mem_compl.2 x.2)]
     simp only [SimpleGraph.irrefl, ↓reduceIte, sub_zero, mul_sum, Equiv.subtypeEquivRight_apply_coe]
     refine sum_congr rfl fun y _ => ?_
     split_ifs <;> ring
   have hp2 : (∑ x : {x : Fin 24 // x ∉ Finset.univ.image r},
       ∑ y : {y : Fin 24 // y ∈ ((Finset.univ.image r)ᶜ).erase x.1},
         ∑ i : Fin 6, if H.Adj (r i) x.1 then 36 * wPair (p (r i)) (p x.1) else 0) =
       306 * ((∑ u ∈ Finset.univ.image r, ∑ v ∈ (Finset.univ.image r)ᶜ,
           if H.Adj u v then wPair (p u) (p v) else 0) +
         (∑ u ∈ (Finset.univ.image r)ᶜ, ∑ v ∈ Finset.univ.image r,
           if H.Adj u v then wPair (p u) (p v) else 0)) := by
     have h1 : (∑ x : {x : Fin 24 // x ∉ Finset.univ.image r},
         ∑ y : {y : Fin 24 // y ∈ ((Finset.univ.image r)ᶜ).erase x.1},
           ∑ i : Fin 6, if H.Adj (r i) x.1 then 36 * wPair (p (r i)) (p x.1) else 0) =
         612 * ∑ x ∈ (Finset.univ.image r)ᶜ, ∑ i : Fin 6,
           if H.Adj (r i) x then wPair (p (r i)) (p x) else 0 := by
       have hconst : ∀ x : {x : Fin 24 // x ∉ Finset.univ.image r},
           (∑ _ : {y : Fin 24 // y ∈ ((Finset.univ.image r)ᶜ).erase x.1},
             ∑ i : Fin 6, if H.Adj (r i) x.1 then 36 * wPair (p (r i)) (p x.1) else 0) =
           17 * ∑ i : Fin 6, if H.Adj (r i) x.1 then 36 * wPair (p (r i)) (p x.1) else 0 := by
         intro x
         rw [sum_const, nsmul_eq_mul]
         have hc : (Finset.univ : Finset {y : Fin 24 // y ∈ ((Finset.univ.image r)ᶜ).erase x.1}).card = 17 := by
           rw [Finset.card_univ]; convert hcard_y x
         rw [hc]; push_cast; rfl
       simp_rw [hconst]
       rw [← Finset.sum_coe_sort (s := (Finset.univ.image r)ᶜ), mul_sum]
       refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun x => by simp) _ _ fun x => ?_
       rw [mul_sum, mul_sum]
       refine sum_congr rfl fun i _ => ?_
       simp only [Equiv.subtypeEquivRight_apply_coe]
       split_ifs <;> ring
     rw [h1]
     have hsym1 : (∑ u ∈ Finset.univ.image r, ∑ v ∈ (Finset.univ.image r)ᶜ,
         if H.Adj u v then wPair (p u) (p v) else 0) =
         ∑ x ∈ (Finset.univ.image r)ᶜ, ∑ i : Fin 6,
           if H.Adj (r i) x then wPair (p (r i)) (p x) else 0 := by
       rw [Finset.sum_comm]
       refine sum_congr rfl fun x _ => ?_
       rw [Finset.sum_image (fun a _ b _ hab => r.injective hab)]
     have hsym2 : (∑ u ∈ (Finset.univ.image r)ᶜ, ∑ v ∈ Finset.univ.image r,
         if H.Adj u v then wPair (p u) (p v) else 0) =
         ∑ x ∈ (Finset.univ.image r)ᶜ, ∑ i : Fin 6,
           if H.Adj (r i) x then wPair (p (r i)) (p x) else 0 := by
       refine sum_congr rfl fun x _ => ?_
       rw [Finset.sum_image (fun a _ b _ hab => r.injective hab)]
       refine sum_congr rfl fun i _ => ?_
       by_cases hadj : H.Adj (r i) x
       · simp [hadj, (H.adj_comm _ _).1 hadj, wPair_symm]
       · have h2 : ¬ H.Adj x (r i) := fun h => hadj ((H.adj_comm _ _).1 h)
         simp [hadj, h2]
     rw [hsym1, hsym2]; ring
   have hp3 : (∑ x : {x : Fin 24 // x ∉ Finset.univ.image r},
       ∑ y : {y : Fin 24 // y ∈ ((Finset.univ.image r)ᶜ).erase x.1},
         ((∑ i : Fin 6, ∑ j : Fin 6, if H.Adj (r i) (r j) then wPair (p (r i)) (p (r j)) else 0) - 64 * 48)) =
       306 * ((∑ u ∈ Finset.univ.image r, ∑ v ∈ Finset.univ.image r,
         if H.Adj u v then wPair (p u) (p v) else 0) - 64 * 48) := by
     have hconst1 : ∀ x : {x : Fin 24 // x ∉ Finset.univ.image r},
         (∑ _ : {y : Fin 24 // y ∈ ((Finset.univ.image r)ᶜ).erase x.1},
           ((∑ i : Fin 6, ∑ j : Fin 6, if H.Adj (r i) (r j) then wPair (p (r i)) (p (r j)) else 0) - 64 * 48)) =
         17 * ((∑ i : Fin 6, ∑ j : Fin 6, if H.Adj (r i) (r j) then wPair (p (r i)) (p (r j)) else 0) - 64 * 48) := by
       intro x
       rw [sum_const, nsmul_eq_mul]
       have hc : (Finset.univ : Finset {y : Fin 24 // y ∈ ((Finset.univ.image r)ᶜ).erase x.1}).card = 17 := by
         rw [Finset.card_univ]; convert hcard_y x
       rw [hc]; norm_num
     simp_rw [hconst1]
     rw [sum_const, nsmul_eq_mul]
     have hcx : (Finset.univ : Finset {x : Fin 24 // x ∉ Finset.univ.image r}).card = 18 := by
       rw [Finset.card_univ]; convert hcard_x
     rw [hcx]
     have hrr : (∑ u ∈ Finset.univ.image r, ∑ v ∈ Finset.univ.image r,
         if H.Adj u v then wPair (p u) (p v) else 0) =
         ∑ i : Fin 6, ∑ j : Fin 6, if H.Adj (r i) (r j) then wPair (p (r i)) (p (r j)) else 0 := by
       rw [Finset.sum_image (fun a _ b _ hab => r.injective hab)]
       refine sum_congr rfl fun i _ => ?_
       rw [Finset.sum_image (fun a _ b _ hab => r.injective hab)]
     rw [hrr]; push_cast; ring
   have hsplitQ : cutQuad H p =
       (∑ u ∈ Finset.univ.image r, ∑ v ∈ Finset.univ.image r,
         if H.Adj u v then wPair (p u) (p v) else 0) +
       (∑ u ∈ Finset.univ.image r, ∑ v ∈ (Finset.univ.image r)ᶜ,
         if H.Adj u v then wPair (p u) (p v) else 0) +
       (∑ u ∈ (Finset.univ.image r)ᶜ, ∑ v ∈ Finset.univ.image r,
         if H.Adj u v then wPair (p u) (p v) else 0) +
       (∑ u ∈ (Finset.univ.image r)ᶜ, ∑ v ∈ (Finset.univ.image r)ᶜ,
         if H.Adj u v then wPair (p u) (p v) else 0) := by
     unfold cutQuad
     have hu := (Finset.sum_add_sum_compl (Finset.univ.image r)
       (fun u => ∑ v : Fin 24, if H.Adj u v then wPair (p u) (p v) else 0)).symm
     rw [hu]
     have hv1 : ∀ u : Fin 24, (∑ v : Fin 24, if H.Adj u v then wPair (p u) (p v) else 0) =
         (∑ v ∈ Finset.univ.image r, if H.Adj u v then wPair (p u) (p v) else 0) +
         (∑ v ∈ (Finset.univ.image r)ᶜ, if H.Adj u v then wPair (p u) (p v) else 0) :=
       fun u => (Finset.sum_add_sum_compl (Finset.univ.image r) _).symm
     simp_rw [hv1, sum_add_distrib]; ring
   rw [hp1, hp2, hp3]
   linarith
 · refine le_of_eq (Eq.symm (sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_))
   have hnot : ¬ matchesR (H.comap (emb8Split6.symm ⟨r, x, y⟩)) R := by
     intro hm; apply hR; intro i j; simpa only [comap_adj, emb8Split6_symm_i] using hm i j
   simp [F_cut6, hnot]
private def I_set (s d : ℕ) : Finset (Fin 8) :=
 univ.filter (fun i : Fin 8 => s ≤ i.val ∧ i.val < s + d)
private def J_set (s d t : ℕ) : Finset (Fin 8) :=
 univ.filter (fun i : Fin 8 =>
   (s ≤ i.val ∧ i.val < s + t) ∨ (s + d ≤ i.val ∧ i.val < s + 2 * d - t))
private def R_set (s : ℕ) : Finset (Fin 8) :=
 univ.filter (fun i : Fin 8 => s ≤ i.val)
private def cCoeff (d t : ℕ) : ℤ :=
 ((Nat.choose d t * Nat.descFactorial d t * Nat.descFactorial (16 + d) (d - t) : ℕ) : ℤ)
private def wCoeff (d t : ℕ) : ℤ :=
 ((Nat.factorial d * Nat.factorial d * Nat.factorial t * Nat.descFactorial (16 + d) (d - t) : ℕ) : ℤ)
private lemma set_cards_ok :
   ∀ d : Fin 5, ∀ t : Fin 5, t.val ≤ d.val →
     let s := 8 - 2 * d.val
     (I_set s d.val).card = d.val ∧
     (J_set s d.val t.val).card = d.val ∧
     (I_set s d.val ∩ J_set s d.val t.val).card = t.val ∧
     (I_set s d.val \ J_set s d.val t.val).card = d.val - t.val ∧
     (J_set s d.val t.val \ I_set s d.val).card = d.val - t.val ∧
     (R_set s \ (I_set s d.val ∪ J_set s d.val t.val)).card = t.val := by
 decide +kernel
private lemma coeff_cancel_24 :
   ∀ d : Fin 5, ∀ t : Fin 5, t.val ≤ d.val →
     cCoeff d.val t.val *
       ((Nat.factorial t.val * Nat.factorial (d.val - t.val) * Nat.factorial (d.val - t.val) *
         Nat.descFactorial (16 + t.val) t.val : ℕ) : ℤ) =
     ((Nat.factorial d.val * Nat.factorial d.val * Nat.descFactorial (16 + d.val) d.val : ℕ) : ℤ) := by
 decide +kernel
private lemma coeff_cancel_8 :
   ∀ d : Fin 5, ∀ t : Fin 5, t.val ≤ d.val →
     cCoeff d.val t.val *
       ((Nat.factorial t.val * Nat.factorial (d.val - t.val) * Nat.factorial (d.val - t.val) *
         Nat.descFactorial t.val t.val : ℕ) : ℤ) =
     wCoeff d.val t.val := by
 decide +kernel
private lemma fiber_card_4piece {N s d t : ℕ} (hsd : s + 2 * d = 8) (h8N : 8 ≤ N) (htd : t ≤ d)
   (r : Fin s ↪ Fin N) (A B : Finset (Fin N))
   (hA : A ∈ ((Finset.univ.image r)ᶜ).powersetCard d)
   (hB : B ∈ ((Finset.univ.image r)ᶜ).powersetCard d)
   (hAB : (A ∩ B).card = t) :
   ((univ : Finset (Fin 8 ↪ Fin N)).filter (fun g : Fin 8 ↪ Fin N =>
       (∀ i : Fin s, g ⟨i.val, by omega⟩ = r i) ∧
       (I_set s d).image g = A ∧ (J_set s d t).image g = B)).card =
     Nat.factorial t * Nat.factorial (d - t) * Nat.factorial (d - t) *
       Nat.descFactorial (N - 8 + t) t := by
 have hd5 : d < 5 := by omega
 have ht5 : t < 5 := by omega
 have hs_eq : s = 8 - 2 * d := by omega
 have hcards := set_cards_ok ⟨d, hd5⟩ ⟨t, ht5⟩ htd
 simp only [← hs_eq] at hcards
 obtain ⟨hIc, hJc, hD1c, hD2c, hD3c, hD4c⟩ := hcards
 let S_r : Finset (Fin N) := (Finset.univ.image r)ᶜ
 have hAs : A ⊆ S_r := (mem_powersetCard.1 hA).1
 have hAc : A.card = d := (mem_powersetCard.1 hA).2
 have hBs : B ⊆ S_r := (mem_powersetCard.1 hB).1
 have hBc : B.card = d := (mem_powersetCard.1 hB).2
 let D1 := I_set s d ∩ J_set s d t
 let D2 := I_set s d \ J_set s d t
 let D3 := J_set s d t \ I_set s d
 let D4 := R_set s \ (I_set s d ∪ J_set s d t)
 let C1 := A ∩ B
 let C2 := A \ B
 let C3 := B \ A
 let C4 := S_r \ (A ∪ B)
 have hC1c : C1.card = t := hAB
 have hC2c : C2.card = d - t := by
   change (A \ B).card = d - t
   have := card_sdiff_add_card_inter A B; omega
 have hC3c : C3.card = d - t := by
   change (B \ A).card = d - t
   have := card_sdiff_add_card_inter B A; rw [inter_comm] at this; omega
 have hABu : (A ∪ B).card = 2 * d - t := by
   have := card_union_add_card_inter A B; omega
 have hSr_c : S_r.card = N - s := by
   simp only [S_r, card_compl, Fintype.card_fin, card_image_of_injective _ r.injective, card_univ]
 have hC4c : C4.card = N - 8 + t := by
   change (S_r \ (A ∪ B)).card = N - 8 + t
   have hsub : A ∪ B ⊆ S_r := union_subset hAs hBs
   have := card_sdiff_add_card_eq_card hsub
   omega
 let Fib : Finset (Fin 8 ↪ Fin N) :=
   (univ : Finset (Fin 8 ↪ Fin N)).filter (fun g : Fin 8 ↪ Fin N =>
     (∀ i : Fin s, g ⟨i.val, by omega⟩ = r i) ∧
     (I_set s d).image g = A ∧ (J_set s d t).image g = B)
 let e : {g : Fin 8 ↪ Fin N // g ∈ Fib} ≃
     (↥D1 ↪ ↥C1) × (↥D2 ↪ ↥C2) × (↥D3 ↪ ↥C3) × (↥D4 ↪ ↥C4) :=
   { toFun := fun ⟨g, hg⟩ =>
       have hg' := (mem_filter.1 hg).2
       have hgr := hg'.1
       have hgI := hg'.2.1
       have hgJ := hg'.2.2
       have hmem1 : ∀ x : ↥D1, g x.1 ∈ C1 := fun ⟨x, hx⟩ => by
         rcases mem_inter.1 hx with ⟨hxI, hxJ⟩
         exact mem_inter.2 ⟨hgI ▸ mem_image_of_mem g hxI, hgJ ▸ mem_image_of_mem g hxJ⟩
       have hmem2 : ∀ x : ↥D2, g x.1 ∈ C2 := fun ⟨x, hx⟩ => by
         rcases mem_sdiff.1 hx with ⟨hxI, hxJ⟩
         refine mem_sdiff.2 ⟨hgI ▸ mem_image_of_mem g hxI, fun hB' => hxJ ?_⟩
         rw [← hgJ] at hB'; rcases mem_image.1 hB' with ⟨y, hyJ, hyx⟩
         have hxy : y = x := g.injective hyx; exact hxy ▸ hyJ
       have hmem3 : ∀ x : ↥D3, g x.1 ∈ C3 := fun ⟨x, hx⟩ => by
         rcases mem_sdiff.1 hx with ⟨hxJ, hxI⟩
         refine mem_sdiff.2 ⟨hgJ ▸ mem_image_of_mem g hxJ, fun hA' => hxI ?_⟩
         rw [← hgI] at hA'; rcases mem_image.1 hA' with ⟨y, hyI, hyx⟩
         have hxy : y = x := g.injective hyx; exact hxy ▸ hyI
       have hmem4 : ∀ x : ↥D4, g x.1 ∈ C4 := fun ⟨x, hx⟩ => by
         rcases mem_sdiff.1 hx with ⟨hxR, hxIJ⟩
         have hxs : s ≤ x.val := (mem_filter.1 hxR).2
         refine mem_sdiff.2 ⟨mem_compl.2 fun hmr => ?_, fun hu => hxIJ ?_⟩
         · rcases mem_image.1 hmr with ⟨i, _, hi⟩
           rw [← hgr i] at hi
           have hval := congrArg Fin.val (g.injective hi)
           simp only at hval
           have hi' := i.isLt; omega
         · rcases mem_union.1 hu with hA' | hB'
           · rw [← hgI] at hA'; rcases mem_image.1 hA' with ⟨y, hyI, hyx⟩
             have hxy : y = x := g.injective hyx; exact mem_union_left _ (hxy ▸ hyI)
           · rw [← hgJ] at hB'; rcases mem_image.1 hB' with ⟨y, hyJ, hyx⟩
             have hxy : y = x := g.injective hyx; exact mem_union_right _ (hxy ▸ hyJ)
       (⟨fun x => ⟨g x.1, hmem1 x⟩, fun a b h => Subtype.ext (g.injective (congrArg Subtype.val h))⟩,
        ⟨fun x => ⟨g x.1, hmem2 x⟩, fun a b h => Subtype.ext (g.injective (congrArg Subtype.val h))⟩,
        ⟨fun x => ⟨g x.1, hmem3 x⟩, fun a b h => Subtype.ext (g.injective (congrArg Subtype.val h))⟩,
        ⟨fun x => ⟨g x.1, hmem4 x⟩, fun a b h => Subtype.ext (g.injective (congrArg Subtype.val h))⟩)
     invFun := fun ⟨f1, f2, f3, f4⟩ =>
       let fn : Fin 8 → Fin N := fun x =>
         if h0 : x.val < s then r ⟨x.val, h0⟩
         else if h1 : x ∈ D1 then (f1 ⟨x, h1⟩).1
         else if h2 : x ∈ D2 then (f2 ⟨x, h2⟩).1
         else if h3 : x ∈ D3 then (f3 ⟨x, h3⟩).1
         else (f4 ⟨x, mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, by omega⟩, fun hu => by
           rcases mem_union.1 hu with hI | hJ
           · by_cases hJ' : x ∈ J_set s d t
             · exact h1 (mem_inter.2 ⟨hI, hJ'⟩)
             · exact h2 (mem_sdiff.2 ⟨hI, hJ'⟩)
           · by_cases hI' : x ∈ I_set s d
             · exact h1 (mem_inter.2 ⟨hI', hJ⟩)
             · exact h3 (mem_sdiff.2 ⟨hJ, hI'⟩)⟩⟩).1
       have hfn_r : ∀ x : Fin 8, (h0 : x.val < s) → fn x ∈ Finset.univ.image r := fun x h0 => by
         simp only [fn, h0, ↓reduceDIte]; exact mem_image_of_mem r (mem_univ _)
       have hfn_1 : ∀ x : Fin 8, ¬ x.val < s → (h1 : x ∈ D1) → fn x ∈ C1 := fun x h0 h1 => by
         simp only [fn, h0, h1, ↓reduceDIte]; exact (f1 ⟨x, h1⟩).2
       have hfn_2 : ∀ x : Fin 8, ¬ x.val < s → x ∉ D1 → (h2 : x ∈ D2) → fn x ∈ C2 := fun x h0 h1 h2 => by
         simp only [fn, h0, h1, h2, ↓reduceDIte]; exact (f2 ⟨x, h2⟩).2
       have hfn_3 : ∀ x : Fin 8, ¬ x.val < s → x ∉ D1 → x ∉ D2 → (h3 : x ∈ D3) → fn x ∈ C3 := fun x h0 h1 h2 h3 => by
         simp only [fn, h0, h1, h2, h3, ↓reduceDIte]; exact (f3 ⟨x, h3⟩).2
       have hfn_4 : ∀ x : Fin 8, ¬ x.val < s → x ∉ D1 → x ∉ D2 → x ∉ D3 → fn x ∈ C4 := fun x h0 h1 h2 h3 => by
         simp only [fn, h0, h1, h2, h3, ↓reduceDIte]; exact (f4 _).2
       have hdisj : ∀ y : Fin N,
           (y ∈ C1 → y ∉ Finset.univ.image r) ∧
           (y ∈ C2 → y ∉ Finset.univ.image r ∧ y ∉ C1) ∧
           (y ∈ C3 → y ∉ Finset.univ.image r ∧ y ∉ C1 ∧ y ∉ C2) ∧
           (y ∈ C4 → y ∉ Finset.univ.image r ∧ y ∉ C1 ∧ y ∉ C2 ∧ y ∉ C3) := fun y =>
         ⟨fun h => mem_compl.1 (hAs (mem_inter.1 h).1),
          fun h => ⟨mem_compl.1 (hAs (mem_sdiff.1 h).1), fun h1 => (mem_sdiff.1 h).2 (mem_inter.1 h1).2⟩,
          fun h => ⟨mem_compl.1 (hBs (mem_sdiff.1 h).1), fun h1 => (mem_sdiff.1 h).2 (mem_inter.1 h1).1,
            fun h2 => (mem_sdiff.1 h).2 (mem_sdiff.1 h2).1⟩,
          fun h => ⟨mem_compl.1 (mem_sdiff.1 h).1,
            fun h1 => (mem_sdiff.1 h).2 (mem_union_left _ (mem_inter.1 h1).1),
            fun h2 => (mem_sdiff.1 h).2 (mem_union_left _ (mem_sdiff.1 h2).1),
            fun h3 => (mem_sdiff.1 h).2 (mem_union_right _ (mem_sdiff.1 h3).1)⟩⟩
       have hinj : Function.Injective fn := by
         intro a b hab
         by_cases ha0 : a.val < s <;> by_cases hb0 : b.val < s
         · simp only [fn, ha0, hb0, ↓reduceDIte] at hab
           exact Fin.ext (Fin.mk.inj (r.injective hab))
         · exfalso
           have har := hfn_r a ha0
           by_cases hb1 : b ∈ D1
           · exact (hdisj (fn b)).1 (hfn_1 b hb0 hb1) (hab ▸ har)
           · by_cases hb2 : b ∈ D2
             · exact ((hdisj (fn b)).2.1 (hfn_2 b hb0 hb1 hb2)).1 (hab ▸ har)
             · by_cases hb3 : b ∈ D3
               · exact ((hdisj (fn b)).2.2.1 (hfn_3 b hb0 hb1 hb2 hb3)).1 (hab ▸ har)
               · exact ((hdisj (fn b)).2.2.2 (hfn_4 b hb0 hb1 hb2 hb3)).1 (hab ▸ har)
         · exfalso
           have hbr := hfn_r b hb0
           by_cases ha1 : a ∈ D1
           · exact (hdisj (fn a)).1 (hfn_1 a ha0 ha1) (hab.symm ▸ hbr)
           · by_cases ha2 : a ∈ D2
             · exact ((hdisj (fn a)).2.1 (hfn_2 a ha0 ha1 ha2)).1 (hab.symm ▸ hbr)
             · by_cases ha3 : a ∈ D3
               · exact ((hdisj (fn a)).2.2.1 (hfn_3 a ha0 ha1 ha2 ha3)).1 (hab.symm ▸ hbr)
               · exact ((hdisj (fn a)).2.2.2 (hfn_4 a ha0 ha1 ha2 ha3)).1 (hab.symm ▸ hbr)
         · by_cases ha1 : a ∈ D1 <;> by_cases hb1 : b ∈ D1
           · simp only [fn, ha0, hb0, ha1, hb1, ↓reduceDIte] at hab
             exact congrArg Subtype.val (f1.injective (Subtype.ext hab))
           · exfalso
             have ha' := hfn_1 a ha0 ha1
             by_cases hb2 : b ∈ D2
             · exact ((hdisj (fn b)).2.1 (hfn_2 b hb0 hb1 hb2)).2 (hab ▸ ha')
             · by_cases hb3 : b ∈ D3
               · exact ((hdisj (fn b)).2.2.1 (hfn_3 b hb0 hb1 hb2 hb3)).2.1 (hab ▸ ha')
               · exact ((hdisj (fn b)).2.2.2 (hfn_4 b hb0 hb1 hb2 hb3)).2.1 (hab ▸ ha')
           · exfalso
             have hb' := hfn_1 b hb0 hb1
             by_cases ha2 : a ∈ D2
             · exact ((hdisj (fn a)).2.1 (hfn_2 a ha0 ha1 ha2)).2 (hab.symm ▸ hb')
             · by_cases ha3 : a ∈ D3
               · exact ((hdisj (fn a)).2.2.1 (hfn_3 a ha0 ha1 ha2 ha3)).2.1 (hab.symm ▸ hb')
               · exact ((hdisj (fn a)).2.2.2 (hfn_4 a ha0 ha1 ha2 ha3)).2.1 (hab.symm ▸ hb')
           · by_cases ha2 : a ∈ D2 <;> by_cases hb2 : b ∈ D2
             · simp only [fn, ha0, hb0, ha1, hb1, ha2, hb2, ↓reduceDIte] at hab
               exact congrArg Subtype.val (f2.injective (Subtype.ext hab))
             · exfalso
               have ha' := hfn_2 a ha0 ha1 ha2
               by_cases hb3 : b ∈ D3
               · exact ((hdisj (fn b)).2.2.1 (hfn_3 b hb0 hb1 hb2 hb3)).2.2 (hab ▸ ha')
               · exact ((hdisj (fn b)).2.2.2 (hfn_4 b hb0 hb1 hb2 hb3)).2.2.1 (hab ▸ ha')
             · exfalso
               have hb' := hfn_2 b hb0 hb1 hb2
               by_cases ha3 : a ∈ D3
               · exact ((hdisj (fn a)).2.2.1 (hfn_3 a ha0 ha1 ha2 ha3)).2.2 (hab.symm ▸ hb')
               · exact ((hdisj (fn a)).2.2.2 (hfn_4 a ha0 ha1 ha2 ha3)).2.2.1 (hab.symm ▸ hb')
             · by_cases ha3 : a ∈ D3 <;> by_cases hb3 : b ∈ D3
               · simp only [fn, ha0, hb0, ha1, hb1, ha2, hb2, ha3, hb3, ↓reduceDIte] at hab
                 exact congrArg Subtype.val (f3.injective (Subtype.ext hab))
               · exfalso
                 exact ((hdisj (fn b)).2.2.2 (hfn_4 b hb0 hb1 hb2 hb3)).2.2.2 (hab ▸ hfn_3 a ha0 ha1 ha2 ha3)
               · exfalso
                 exact ((hdisj (fn a)).2.2.2 (hfn_4 a ha0 ha1 ha2 ha3)).2.2.2 (hab.symm ▸ hfn_3 b hb0 hb1 hb2 hb3)
               · simp only [fn, ha0, hb0, ha1, hb1, ha2, hb2, ha3, hb3, ↓reduceDIte] at hab
                 exact congrArg Subtype.val (f4.injective (Subtype.ext hab))
       let g : Fin 8 ↪ Fin N := ⟨fn, hinj⟩
       have hIsub : (I_set s d).image g ⊆ A := by
         intro y hy; rcases mem_image.1 hy with ⟨x, hxI, rfl⟩
         have hx0 : ¬ x.val < s := by have := (mem_filter.1 hxI).2.1; omega
         by_cases hxJ : x ∈ J_set s d t
         · exact (mem_inter.1 (hfn_1 x hx0 (mem_inter.2 ⟨hxI, hxJ⟩))).1
         · exact (mem_sdiff.1 (hfn_2 x hx0 (fun h => hxJ (mem_inter.1 h).2) (mem_sdiff.2 ⟨hxI, hxJ⟩))).1
       have hJsub : (J_set s d t).image g ⊆ B := by
         intro y hy; rcases mem_image.1 hy with ⟨x, hxJ, rfl⟩
         have hx0 : ¬ x.val < s := by
           have := (mem_filter.1 hxJ).2; rcases this with h | h <;> omega
         by_cases hxI : x ∈ I_set s d
         · exact (mem_inter.1 (hfn_1 x hx0 (mem_inter.2 ⟨hxI, hxJ⟩))).2
         · exact (mem_sdiff.1 (hfn_3 x hx0 (fun h => hxI (mem_inter.1 h).1)
             (fun h => hxI (mem_sdiff.1 h).1) (mem_sdiff.2 ⟨hxJ, hxI⟩))).1
       ⟨g, mem_filter.2 ⟨mem_univ _,
         fun i => by simp [g, fn, i.isLt],
         eq_of_subset_of_card_le hIsub (by rw [card_image_of_injective _ g.injective, hIc, hAc]),
         eq_of_subset_of_card_le hJsub (by rw [card_image_of_injective _ g.injective, hJc, hBc])⟩⟩
     left_inv := fun ⟨g, hg⟩ => by
       apply Subtype.ext; apply Function.Embedding.ext; intro x
       have hgr := (mem_filter.1 hg).2.1
       change (if h0 : x.val < s then r ⟨x.val, h0⟩
         else if h1 : x ∈ D1 then g x
         else if h2 : x ∈ D2 then g x
         else if h3 : x ∈ D3 then g x
         else g x) = g x
       by_cases h0 : x.val < s
       · simp only [h0, ↓reduceDIte]
         exact (hgr ⟨x.val, h0⟩).symm.trans (congrArg g (Fin.ext rfl))
       · simp only [h0, ↓reduceDIte]; split_ifs <;> rfl
     right_inv := fun ⟨f1, f2, f3, f4⟩ => by
       refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
       · apply Function.Embedding.ext; intro ⟨x, hx⟩; apply Subtype.ext
         have h0 : ¬ x.val < s := by have := (mem_filter.1 (mem_inter.1 hx).1).2.1; omega
         change (if h0' : x.val < s then r ⟨x.val, h0'⟩
           else if h1 : x ∈ D1 then (f1 ⟨x, h1⟩).1
           else if h2 : x ∈ D2 then (f2 ⟨x, h2⟩).1
           else if h3 : x ∈ D3 then (f3 ⟨x, h3⟩).1
           else (f4 _).1) = (f1 ⟨x, hx⟩).1
         simp only [h0, hx, ↓reduceDIte]
       · apply Function.Embedding.ext; intro ⟨x, hx⟩; apply Subtype.ext
         have h0 : ¬ x.val < s := by have := (mem_filter.1 (mem_sdiff.1 hx).1).2.1; omega
         have h1 : x ∉ D1 := fun h => (mem_sdiff.1 hx).2 (mem_inter.1 h).2
         change (if h0' : x.val < s then r ⟨x.val, h0'⟩
           else if h1' : x ∈ D1 then (f1 ⟨x, h1'⟩).1
           else if h2 : x ∈ D2 then (f2 ⟨x, h2⟩).1
           else if h3 : x ∈ D3 then (f3 ⟨x, h3⟩).1
           else (f4 _).1) = (f2 ⟨x, hx⟩).1
         simp only [h0, h1, hx, ↓reduceDIte]
       · apply Function.Embedding.ext; intro ⟨x, hx⟩; apply Subtype.ext
         have h0 : ¬ x.val < s := by
           have := (mem_filter.1 (mem_sdiff.1 hx).1).2; rcases this with h | h <;> omega
         have h1 : x ∉ D1 := fun h => (mem_sdiff.1 hx).2 (mem_inter.1 h).1
         have h2 : x ∉ D2 := fun h => (mem_sdiff.1 hx).2 (mem_sdiff.1 h).1
         change (if h0' : x.val < s then r ⟨x.val, h0'⟩
           else if h1' : x ∈ D1 then (f1 ⟨x, h1'⟩).1
           else if h2' : x ∈ D2 then (f2 ⟨x, h2'⟩).1
           else if h3 : x ∈ D3 then (f3 ⟨x, h3⟩).1
           else (f4 _).1) = (f3 ⟨x, hx⟩).1
         simp only [h0, h1, h2, hx, ↓reduceDIte]
       · apply Function.Embedding.ext; intro ⟨x, hx⟩; apply Subtype.ext
         have h0 : ¬ x.val < s := by have := (mem_filter.1 (mem_sdiff.1 hx).1).2; omega
         have h1 : x ∉ D1 := fun h => (mem_sdiff.1 hx).2 (mem_union_left _ (mem_inter.1 h).1)
         have h2 : x ∉ D2 := fun h => (mem_sdiff.1 hx).2 (mem_union_left _ (mem_sdiff.1 h).1)
         have h3 : x ∉ D3 := fun h => (mem_sdiff.1 hx).2 (mem_union_right _ (mem_sdiff.1 h).1)
         change (if h0' : x.val < s then r ⟨x.val, h0'⟩
           else if h1' : x ∈ D1 then (f1 ⟨x, h1'⟩).1
           else if h2' : x ∈ D2 then (f2 ⟨x, h2'⟩).1
           else if h3' : x ∈ D3 then (f3 ⟨x, h3'⟩).1
           else (f4 _).1) = (f4 ⟨x, hx⟩).1
         simp only [h0, h1, h2, h3, ↓reduceDIte] }
 have hcard := Fintype.card_congr e
 rw [Fintype.card_coe] at hcard
 have hFib_eq : (univ : Finset (Fin 8 ↪ Fin N)).filter (fun g : Fin 8 ↪ Fin N =>
       (∀ i : Fin s, g ⟨i.val, by omega⟩ = r i) ∧
       (I_set s d).image g = A ∧ (J_set s d t).image g = B) = Fib := by
   ext g; simp [Fib]
 rw [hFib_eq, hcard, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
   Fintype.card_embedding_eq, Fintype.card_embedding_eq,
   Fintype.card_embedding_eq, Fintype.card_embedding_eq,
   Fintype.card_coe, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe,
   Fintype.card_coe, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe,
   hD1c, hD2c, hD3c, hD4c, hC1c, hC2c, hC3c, hC4c,
   Nat.descFactorial_self, Nat.descFactorial_self]
 ring
private lemma sum_sos8_fiber {N s d t : ℕ} (hsd : s + 2 * d = 8) (h8N : 8 ≤ N) (htd : t ≤ d)
   (r : Fin s ↪ Fin N) (u : Finset (Fin N) → ℤ) :
   (∑ g ∈ (univ : Finset (Fin 8 ↪ Fin N)).filter (fun g : Fin 8 ↪ Fin N => ∀ i : Fin s, g ⟨i.val, by omega⟩ = r i),
       u ((I_set s d).image g) * u ((J_set s d t).image g)) =
     ((Nat.factorial t * Nat.factorial (d - t) * Nat.factorial (d - t) *
       Nat.descFactorial (N - 8 + t) t : ℕ) : ℤ) *
     ∑ p ∈ (((Finset.univ.image r)ᶜ).powersetCard d ×ˢ ((Finset.univ.image r)ᶜ).powersetCard d).filter
         (fun p => (p.1 ∩ p.2).card = t), u p.1 * u p.2 := by
 have hd5 : d < 5 := by omega
 have ht5 : t < 5 := by omega
 have hs_eq : s = 8 - 2 * d := by omega
 have hcards := set_cards_ok ⟨d, hd5⟩ ⟨t, ht5⟩ htd
 simp only [← hs_eq] at hcards
 obtain ⟨hIc, hJc, hD1c, _, _, _⟩ := hcards
 let Ext : Finset (Fin 8 ↪ Fin N) :=
   (univ : Finset (Fin 8 ↪ Fin N)).filter (fun g : Fin 8 ↪ Fin N => ∀ i : Fin s, g ⟨i.val, by omega⟩ = r i)
 let Pairs := (((Finset.univ.image r)ᶜ).powersetCard d ×ˢ ((Finset.univ.image r)ᶜ).powersetCard d).filter
   (fun p => (p.1 ∩ p.2).card = t)
 have hmaps : ∀ g ∈ Ext, ((I_set s d).image g, (J_set s d t).image g) ∈ Pairs := by
   intro g hg
   have hgr := (mem_filter.1 hg).2
   refine mem_filter.2 ⟨mem_product.2 ⟨mem_powersetCard.2 ⟨?_, ?_⟩, mem_powersetCard.2 ⟨?_, ?_⟩⟩, ?_⟩
   · intro y hy; rcases mem_image.1 hy with ⟨x, hxI, rfl⟩
     refine mem_compl.2 fun hmr => ?_
     rcases mem_image.1 hmr with ⟨i, _, hi⟩
     rw [← hgr i] at hi
     have hval := congrArg Fin.val (g.injective hi)
     simp only at hval
     have hx := (mem_filter.1 hxI).2.1; have hi' := i.isLt; omega
   · rw [card_image_of_injective _ g.injective, hIc]
   · intro y hy; rcases mem_image.1 hy with ⟨x, hxJ, rfl⟩
     refine mem_compl.2 fun hmr => ?_
     rcases mem_image.1 hmr with ⟨i, _, hi⟩
     rw [← hgr i] at hi
     have hval := congrArg Fin.val (g.injective hi)
     simp only at hval
     have hx := (mem_filter.1 hxJ).2; have hi' := i.isLt; rcases hx with h | h <;> omega
   · rw [card_image_of_injective _ g.injective, hJc]
   · rw [← image_inter _ _ g.injective, card_image_of_injective _ g.injective, hD1c]
 rw [← Finset.sum_fiberwise_of_maps_to (g := fun g : Fin 8 ↪ Fin N => ((I_set s d).image g, (J_set s d t).image g)) hmaps, mul_sum]
 refine sum_congr rfl fun p hp => ?_
 have hconst : ∀ g ∈ Ext.filter (fun g : Fin 8 ↪ Fin N => ((I_set s d).image g, (J_set s d t).image g) = p),
     u ((I_set s d).image g) * u ((J_set s d t).image g) = u p.1 * u p.2 := by
   intro g hg
   have heq := (mem_filter.1 hg).2
   have h1 : (I_set s d).image g = p.1 := congrArg Prod.fst heq
   have h2 : (J_set s d t).image g = p.2 := congrArg Prod.snd heq
   rw [h1, h2]
 rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
 congr 1
 have hfilt : Ext.filter (fun g : Fin 8 ↪ Fin N => ((I_set s d).image g, (J_set s d t).image g) = p) =
     (univ : Finset (Fin 8 ↪ Fin N)).filter (fun g : Fin 8 ↪ Fin N =>
       (∀ i : Fin s, g ⟨i.val, by omega⟩ = r i) ∧
       (I_set s d).image g = p.1 ∧ (J_set s d t).image g = p.2) := by
   ext g; simp [Ext, Prod.ext_iff]
 rw [show (Ext.filter (fun g : Fin 8 ↪ Fin N => ((I_set s d).image g, (J_set s d t).image g) = p)).card =
     ((univ : Finset (Fin 8 ↪ Fin N)).filter (fun g : Fin 8 ↪ Fin N =>
       (∀ i : Fin s, g ⟨i.val, by omega⟩ = r i) ∧
       (I_set s d).image g = p.1 ∧ (J_set s d t).image g = p.2)).card from congrArg Finset.card hfilt]
 rcases mem_filter.1 hp with ⟨hprod, hAB⟩
 rcases mem_product.1 hprod with ⟨hA, hB⟩
 exact_mod_cast fiber_card_4piece hsd h8N htd r p.1 p.2 hA hB hAB
private def matchesS {s : ℕ} (hs8 : s ≤ 8) (G : SimpleGraph (Fin 8)) (σ : SimpleGraph (Fin s)) : Prop :=
 ∀ i j : Fin s, G.Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ↔ σ.Adj i j
private noncomputable def F_sos8 {s d : ℕ} (hsd : s + 2 * d = 8) (σ : SimpleGraph (Fin s))
   (u : SimpleGraph (Fin 8) → Finset (Fin 8) → ℤ) (G : SimpleGraph (Fin 8)) : ℤ :=
 if matchesS (by omega) G σ then
   ∑ t : Fin (d + 1), cCoeff d t.val * u G (I_set s d) * u G (J_set s d t.val)
 else 0
private lemma sum_sos8_nonneg {s d : ℕ} (hsd : s + 2 * d = 8) (H : SimpleGraph (Fin 24))
   (σ : SimpleGraph (Fin s))
   (u_graph : SimpleGraph (Fin 8) → Finset (Fin 8) → ℤ)
   (u_H : (Fin s ↪ Fin 24) → Finset (Fin 24) → ℤ)
   (hu : ∀ (g : Fin 8 ↪ Fin 24) (S : Finset (Fin 8)),
     S ⊆ R_set s →
     u_graph (H.comap g) S = u_H ((Fin.castLEEmb (by omega : s ≤ 8)).trans g) (S.image g)) :
   0 ≤ ∑ g : Fin 8 ↪ Fin 24, F_sos8 hsd σ u_graph (H.comap g) := by
 have hd5 : d < 5 := by omega
 have hmaps : ∀ g ∈ (univ : Finset (Fin 8 ↪ Fin 24)),
     (Fin.castLEEmb (by omega : s ≤ 8)).trans g ∈ (univ : Finset (Fin s ↪ Fin 24)) :=
   fun _ _ => mem_univ _
 rw [← Finset.sum_fiberwise_of_maps_to hmaps]
 refine sum_nonneg fun r _ => ?_
 have hfilt_eq : (univ : Finset (Fin 8 ↪ Fin 24)).filter
     (fun g => (Fin.castLEEmb (by omega : s ≤ 8)).trans g = r) =
     (univ : Finset (Fin 8 ↪ Fin 24)).filter (fun g => ∀ i : Fin s, g ⟨i.val, by omega⟩ = r i) := by
   ext g; simp only [mem_filter, mem_univ, true_and, Function.Embedding.ext_iff,
     Function.Embedding.trans_apply, Fin.castLEEmb_apply]; rfl
 rw [hfilt_eq]
 by_cases hR : ∀ i j : Fin s, H.Adj (r i) (r j) ↔ σ.Adj i j
 · have hterm : ∀ g ∈ (univ : Finset (Fin 8 ↪ Fin 24)).filter
       (fun g => ∀ i : Fin s, g ⟨i.val, by omega⟩ = r i),
       F_sos8 hsd σ u_graph (H.comap g) =
         ∑ t : Fin (d + 1), cCoeff d t.val *
           (u_H r ((I_set s d).image g) * u_H r ((J_set s d t.val).image g)) := by
     intro g hg
     have hgr := (mem_filter.1 hg).2
     have hm : matchesS (by omega) (H.comap g) σ := by
       intro i j; simp only [comap_adj, hgr]; exact hR i j
     have hrg : (Fin.castLEEmb (by omega : s ≤ 8)).trans g = r := by
       ext i; exact congrArg Fin.val (hgr i)
     unfold F_sos8
     simp only [hm, ↓reduceIte]
     refine sum_congr rfl fun t _ => ?_
     have hIsub : I_set s d ⊆ R_set s := fun x hx =>
       mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2.1⟩
     have hJsub : J_set s d t.val ⊆ R_set s := fun x hx => by
       refine mem_filter.2 ⟨mem_univ _, ?_⟩
       rcases (mem_filter.1 hx).2 with h | h <;> omega
     rw [hu g (I_set s d) hIsub, hu g (J_set s d t.val) hJsub, hrg]; ring
   rw [sum_congr rfl hterm, Finset.sum_comm]
   have hstep : ∀ t : Fin (d + 1),
       (∑ g ∈ (univ : Finset (Fin 8 ↪ Fin 24)).filter (fun g => ∀ i : Fin s, g ⟨i.val, by omega⟩ = r i),
         cCoeff d t.val * (u_H r ((I_set s d).image g) * u_H r ((J_set s d t.val).image g))) =
       ((Nat.factorial d * Nat.factorial d * Nat.descFactorial (16 + d) d : ℕ) : ℤ) *
       ∑ p ∈ (((Finset.univ.image r)ᶜ).powersetCard d ×ˢ ((Finset.univ.image r)ᶜ).powersetCard d).filter
         (fun p => (p.1 ∩ p.2).card = t.val), u_H r p.1 * u_H r p.2 := by
     intro t
     rw [← mul_sum, sum_sos8_fiber hsd (by decide : 8 ≤ 24) (by omega) r (u_H r), ← mul_assoc]
     congr 1
     exact coeff_cancel_24 ⟨d, hd5⟩ ⟨t.val, by omega⟩ (show t.val ≤ d by omega)
   simp_rw [hstep, ← mul_sum]
   have hpart : (∑ t : Fin (d + 1),
       ∑ p ∈ (((Finset.univ.image r)ᶜ).powersetCard d ×ˢ ((Finset.univ.image r)ᶜ).powersetCard d).filter
         (fun p => (p.1 ∩ p.2).card = t.val), u_H r p.1 * u_H r p.2) =
       ∑ p ∈ ((Finset.univ.image r)ᶜ).powersetCard d ×ˢ ((Finset.univ.image r)ᶜ).powersetCard d,
         u_H r p.1 * u_H r p.2 := by
     let P := ((Finset.univ.image r)ᶜ).powersetCard d ×ˢ ((Finset.univ.image r)ᶜ).powersetCard d
     let f_idx : Finset (Fin 24) × Finset (Fin 24) → Fin (d + 1) := fun p =>
       if h : (p.1 ∩ p.2).card < d + 1 then ⟨(p.1 ∩ p.2).card, h⟩ else ⟨0, by omega⟩
     rw [← Finset.sum_fiberwise_of_maps_to (s := P) (g := f_idx) (t := univ) (fun _ _ => mem_univ _)]
     refine sum_congr rfl fun t _ => ?_
     refine sum_congr ?_ (fun _ _ => rfl)
     ext p
     simp only [mem_filter, P]
     refine and_congr_right fun hp => ?_
     have hle : (p.1 ∩ p.2).card ≤ d := by
       have h1 : (p.1 ∩ p.2).card ≤ p.1.card := card_le_card inter_subset_left
       have h2 : p.1.card = d := (mem_powersetCard.1 (mem_product.1 hp).1).2
       omega
     have hlt : (p.1 ∩ p.2).card < d + 1 := by omega
     simp only [f_idx, hlt, ↓reduceDIte, Fin.ext_iff]
   rw [hpart, Finset.sum_product]
   have hsq : (∑ x ∈ ((Finset.univ.image r)ᶜ).powersetCard d,
       ∑ y ∈ ((Finset.univ.image r)ᶜ).powersetCard d, u_H r x * u_H r y) =
       (∑ x ∈ ((Finset.univ.image r)ᶜ).powersetCard d, u_H r x) *
       (∑ y ∈ ((Finset.univ.image r)ᶜ).powersetCard d, u_H r y) := by
     rw [Finset.sum_mul]; refine sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
   rw [hsq]
   exact mul_nonneg (by positivity) (mul_self_nonneg _)
 · refine le_of_eq (Eq.symm (sum_eq_zero fun g hg => ?_))
   have hgr := (mem_filter.1 hg).2
   have hnot : ¬ matchesS (by omega) (H.comap g) σ := by
     intro hm; apply hR; intro i j; simpa only [comap_adj, hgr] using hm i j
   simp [F_sos8, hnot]
private noncomputable def permEquivEmb8 : Equiv.Perm (Fin 8) ≃ (Fin 8 ↪ Fin 8) where
 toFun σ := σ.toEmbedding
 invFun g := Equiv.ofBijective g (Finite.injective_iff_bijective.1 g.injective)
 left_inv σ := by ext i; rfl
 right_inv g := by ext i; rfl
private lemma symm_sos8_eq {s d : ℕ} (hsd : s + 2 * d = 8) (G : SimpleGraph (Fin 8))
   (σ : SimpleGraph (Fin s))
   (u_graph : SimpleGraph (Fin 8) → Finset (Fin 8) → ℤ)
   (u_G : (Fin s ↪ Fin 8) → Finset (Fin 8) → ℤ)
   (hu : ∀ (g : Fin 8 ↪ Fin 8) (S : Finset (Fin 8)),
     S ⊆ R_set s →
     u_graph (G.comap g) S = u_G ((Fin.castLEEmb (by omega : s ≤ 8)).trans g) (S.image g)) :
   (∑ π : Equiv.Perm (Fin 8), F_sos8 hsd σ u_graph (G.comap π)) =
     ∑ r ∈ (univ : Finset (Fin s ↪ Fin 8)).filter
         (fun r => ∀ i j : Fin s, G.Adj (r i) (r j) ↔ σ.Adj i j),
       ∑ p ∈ ((Finset.univ.image r)ᶜ).powersetCard d ×ˢ ((Finset.univ.image r)ᶜ).powersetCard d,
         wCoeff d (p.1 ∩ p.2).card * (u_G r p.1 * u_G r p.2) := by
 have hd5 : d < 5 := by omega
 have hperm : (∑ π : Equiv.Perm (Fin 8), F_sos8 hsd σ u_graph (G.comap π)) =
     ∑ g : Fin 8 ↪ Fin 8, F_sos8 hsd σ u_graph (G.comap g) :=
   Fintype.sum_equiv permEquivEmb8 _ _ (fun _ => rfl)
 rw [hperm]
 rw [← Finset.sum_fiberwise_of_maps_to (g := fun g : Fin 8 ↪ Fin 8 =>
     (Fin.castLEEmb (by omega : s ≤ 8)).trans g) (t := univ) (fun _ _ => mem_univ _)]
 rw [Finset.sum_filter]
 refine sum_congr rfl fun r _ => ?_
 have hfilt_eq : (univ : Finset (Fin 8 ↪ Fin 8)).filter
     (fun g => (Fin.castLEEmb (by omega : s ≤ 8)).trans g = r) =
     (univ : Finset (Fin 8 ↪ Fin 8)).filter (fun g => ∀ i : Fin s, g ⟨i.val, by omega⟩ = r i) := by
   ext g; simp only [mem_filter, mem_univ, true_and, Function.Embedding.ext_iff,
     Function.Embedding.trans_apply, Fin.castLEEmb_apply]; rfl
 rw [hfilt_eq]
 by_cases hR : ∀ i j : Fin s, G.Adj (r i) (r j) ↔ σ.Adj i j
 · rw [if_pos hR]
   have hterm : ∀ g ∈ (univ : Finset (Fin 8 ↪ Fin 8)).filter
       (fun g => ∀ i : Fin s, g ⟨i.val, by omega⟩ = r i),
       F_sos8 hsd σ u_graph (G.comap g) =
         ∑ t : Fin (d + 1), cCoeff d t.val *
           (u_G r ((I_set s d).image g) * u_G r ((J_set s d t.val).image g)) := by
     intro g hg
     have hgr := (mem_filter.1 hg).2
     have hm : matchesS (by omega) (G.comap g) σ := by
       intro i j; simp only [comap_adj, hgr]; exact hR i j
     have hrg : (Fin.castLEEmb (by omega : s ≤ 8)).trans g = r := by
       ext i; exact congrArg Fin.val (hgr i)
     unfold F_sos8
     simp only [hm, ↓reduceIte]
     refine sum_congr rfl fun t _ => ?_
     have hIsub : I_set s d ⊆ R_set s := fun x hx =>
       mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2.1⟩
     have hJsub : J_set s d t.val ⊆ R_set s := fun x hx => by
       refine mem_filter.2 ⟨mem_univ _, ?_⟩
       rcases (mem_filter.1 hx).2 with h | h <;> omega
     rw [hu g (I_set s d) hIsub, hu g (J_set s d t.val) hJsub, hrg]; ring
   rw [sum_congr rfl hterm, Finset.sum_comm]
   have hstep : ∀ t : Fin (d + 1),
       (∑ g ∈ (univ : Finset (Fin 8 ↪ Fin 8)).filter (fun g => ∀ i : Fin s, g ⟨i.val, by omega⟩ = r i),
         cCoeff d t.val * (u_G r ((I_set s d).image g) * u_G r ((J_set s d t.val).image g))) =
       ∑ p ∈ (((Finset.univ.image r)ᶜ).powersetCard d ×ˢ ((Finset.univ.image r)ᶜ).powersetCard d).filter
         (fun p => (p.1 ∩ p.2).card = t.val), wCoeff d (p.1 ∩ p.2).card * (u_G r p.1 * u_G r p.2) := by
     intro t
     rw [← mul_sum, sum_sos8_fiber hsd (le_refl 8) (by omega) r (u_G r), ← mul_assoc]
     have h8 : 8 - 8 + t.val = t.val := by omega
     rw [h8, coeff_cancel_8 ⟨d, hd5⟩ ⟨t.val, by omega⟩ (show t.val ≤ d by omega), mul_sum]
     refine sum_congr rfl fun p hp => ?_
     rw [(mem_filter.1 hp).2]
   simp_rw [hstep]
   let P := ((Finset.univ.image r)ᶜ).powersetCard d ×ˢ ((Finset.univ.image r)ᶜ).powersetCard d
   let f_idx : Finset (Fin 8) × Finset (Fin 8) → Fin (d + 1) := fun p =>
     if h : (p.1 ∩ p.2).card < d + 1 then ⟨(p.1 ∩ p.2).card, h⟩ else ⟨0, by omega⟩
   rw [← Finset.sum_fiberwise_of_maps_to (s := P) (g := f_idx) (t := univ) (fun _ _ => mem_univ _)]
   refine sum_congr rfl fun t _ => ?_
   refine sum_congr ?_ (fun _ _ => rfl)
   ext p
   simp only [mem_filter, P]
   refine and_congr_right fun hp => ?_
   have hle : (p.1 ∩ p.2).card ≤ d := by
     have h1 : (p.1 ∩ p.2).card ≤ p.1.card := card_le_card inter_subset_left
     have h2 : p.1.card = d := (mem_powersetCard.1 (mem_product.1 hp).1).2
     omega
   have hlt : (p.1 ∩ p.2).card < d + 1 := by omega
   simp only [f_idx, hlt, ↓reduceDIte, Fin.ext_iff]
 · simp only [hR, ↓reduceIte]
   refine sum_eq_zero fun g hg => ?_
   have hgr := (mem_filter.1 hg).2
   have hnot : ¬ matchesS (by omega) (G.comap g) σ := by
     intro hm; apply hR; intro i j; simpa only [comap_adj, hgr] using hm i j
   simp [F_sos8, hnot]
private noncomputable def vCode {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
 32 * (∑ u : Fin n, if G.Adj v u then 1 else 0) +
   ∑ u : Fin n, if G.Adj v u then (∑ w : Fin n, if G.Adj u w then 1 else 0) else 0
private lemma vCode_comap {n : ℕ} (G : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n)) (v : Fin n) :
   vCode (G.comap π) v = vCode G (π v) := by
 unfold vCode
 simp only [comap_adj]
 have hdeg : ∀ a : Fin n,
     (∑ u : Fin n, if G.Adj (π a) (π u) then (1 : ℕ) else 0) =
     ∑ u : Fin n, if G.Adj (π a) u then (1 : ℕ) else 0 := fun a =>
   Fintype.sum_equiv π _ _ (fun _ => rfl)
 rw [hdeg v]
 congr 1
 refine Fintype.sum_equiv π _ _ fun u => ?_
 rw [hdeg u]
private def packList256 : List ℕ → ℕ
 | [] => 0
 | x :: xs => packList256 xs * 256 + x
private noncomputable def fpGraph {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
 packList256 (((Finset.univ : Finset (Fin n)).val.map (vCode G)).sort (· ≤ ·)).reverse
private lemma fpGraph_comap {n : ℕ} (G : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n)) :
   fpGraph (G.comap π) = fpGraph G := by
 unfold fpGraph
 congr 2
 have hmap : (Finset.univ : Finset (Fin n)).val.map (vCode (G.comap π)) =
     (Finset.univ : Finset (Fin n)).val.map (vCode G) := by
   have hcomp : vCode (G.comap π) = vCode G ∘ π := funext (vCode_comap G π)
   rw [hcomp, ← Multiset.map_map]
   congr 1
   have hbij : (Finset.univ : Finset (Fin n)).map π.toEmbedding = Finset.univ := by
     ext x; simp only [mem_map, mem_univ, true_and, iff_true, Equiv.coe_toEmbedding]
     exact ⟨π.symm x, by simp⟩
   exact (Finset.map_val _ _).symm.trans (congrArg Finset.val hbij)
 rw [hmap]
private lemma fpGraph_ne_no_emb {s : ℕ} (G : SimpleGraph (Fin 8)) (σ : SimpleGraph (Fin s))
   (S : Finset (Fin 8)) (enumS : Fin s ↪ Fin 8) (himg : Finset.univ.image enumS = S)
   (hfp : fpGraph (G.comap enumS) ≠ fpGraph σ) :
   ¬ ∃ r : Fin s ↪ Fin 8, Finset.univ.image r = S ∧
     ∀ i j : Fin s, G.Adj (r i) (r j) ↔ σ.Adj i j := by
 rintro ⟨r, hrS, hrAdj⟩
 have hmem : ∀ i : Fin s, ∃ j : Fin s, enumS j = r i := by
   intro i
   have hi : r i ∈ Finset.univ.image enumS := himg.symm ▸ hrS ▸ mem_image_of_mem r (mem_univ i)
   rcases mem_image.1 hi with ⟨j, _, hj⟩
   exact ⟨j, hj⟩
 let f : Fin s → Fin s := fun i => (hmem i).choose
 have hf_spec : ∀ i : Fin s, enumS (f i) = r i := fun i => (hmem i).choose_spec
 have hfinj : Function.Injective f := by
   intro a b hab
   exact r.injective ((hf_spec a).symm.trans ((congrArg enumS hab).trans (hf_spec b)))
 let π : Equiv.Perm (Fin s) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfinj)
 have hGeq : (G.comap enumS).comap π = σ := by
   ext i j
   simp only [comap_adj, π, Equiv.ofBijective_apply, hf_spec]
   exact hrAdj i j
 apply hfp
 rw [← hGeq, fpGraph_comap]
private def isAut {s : ℕ} (σ : SimpleGraph (Fin s)) (τ : Equiv.Perm (Fin s)) : Prop :=
 ∀ i j : Fin s, σ.Adj (τ i) (τ j) ↔ σ.Adj i j
private lemma sum_emb_by_subset_aut {s : ℕ} (G : SimpleGraph (Fin 8)) (σ : SimpleGraph (Fin s))
   (f : (Fin s ↪ Fin 8) → ℤ)
   (embOfSub : Finset (Fin 8) → Option (Fin s ↪ Fin 8))
   (h_some : ∀ S ∈ (Finset.univ : Finset (Fin 8)).powersetCard s, ∀ r0 : Fin s ↪ Fin 8,
     embOfSub S = some r0 →
       Finset.univ.image r0 = S ∧ ∀ i j : Fin s, G.Adj (r0 i) (r0 j) ↔ σ.Adj i j)
   (h_none : ∀ S ∈ (Finset.univ : Finset (Fin 8)).powersetCard s,
     embOfSub S = none →
       ¬ ∃ r : Fin s ↪ Fin 8, Finset.univ.image r = S ∧
         ∀ i j : Fin s, G.Adj (r i) (r j) ↔ σ.Adj i j) :
   (∑ r ∈ (Finset.univ : Finset (Fin s ↪ Fin 8)).filter
       (fun r : Fin s ↪ Fin 8 => ∀ i j : Fin s, G.Adj (r i) (r j) ↔ σ.Adj i j), f r) =
     ∑ S ∈ (Finset.univ : Finset (Fin 8)).powersetCard s,
       match embOfSub S with
       | none => 0
       | some r0 =>
         ∑ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin s))).filter (isAut σ),
           f (τ.toEmbedding.trans r0) := by
 let Embs := (Finset.univ : Finset (Fin s ↪ Fin 8)).filter
   (fun r : Fin s ↪ Fin 8 => ∀ i j : Fin s, G.Adj (r i) (r j) ↔ σ.Adj i j)
 have hmaps : ∀ r ∈ Embs, Finset.univ.image r ∈ (Finset.univ : Finset (Fin 8)).powersetCard s := by
   intro r _
   exact mem_powersetCard.2 ⟨subset_univ _, by rw [card_image_of_injective _ r.injective, card_univ, Fintype.card_fin]⟩
 rw [← Finset.sum_fiberwise_of_maps_to (g := fun r : Fin s ↪ Fin 8 => Finset.univ.image r) hmaps]
 refine sum_congr rfl fun S hS => ?_
 cases hopt : embOfSub S with
 | none =>
   refine sum_eq_zero fun r hr => ?_
   rcases mem_filter.1 hr with ⟨hrE, hrS⟩
   exact absurd ⟨r, hrS, (mem_filter.1 hrE).2⟩ (h_none S hS hopt)
 | some r0 =>
   obtain ⟨hr0S, hr0Adj⟩ := h_some S hS r0 hopt
   refine Finset.sum_nbij'
     (fun r =>
       if h : Finset.univ.image r = S then
         Equiv.ofBijective (fun i =>
           (mem_image.1 (hr0S.symm ▸ h ▸ mem_image_of_mem r (mem_univ i))).choose)
           (Finite.injective_iff_bijective.1 fun a b hab => by
             have ha := (mem_image.1 (hr0S.symm ▸ h ▸ mem_image_of_mem r (mem_univ a))).choose_spec.2
             have hb := (mem_image.1 (hr0S.symm ▸ h ▸ mem_image_of_mem r (mem_univ b))).choose_spec.2
             exact r.injective (ha.symm.trans ((congrArg r0 hab).trans hb)))
       else Equiv.refl _)
     (fun τ => τ.toEmbedding.trans r0)
     ?_ ?_ ?_ ?_ ?_
   · intro r hr
     rcases mem_filter.1 hr with ⟨hrE, hrS⟩
     have hrAdj := (mem_filter.1 hrE).2
     refine mem_filter.2 ⟨mem_univ _, fun i j => ?_⟩
     simp only [hrS, ↓reduceDIte, Equiv.ofBijective_apply]
     have hi := (mem_image.1 (hr0S.symm ▸ hrS ▸ mem_image_of_mem r (mem_univ i))).choose_spec.2
     have hj := (mem_image.1 (hr0S.symm ▸ hrS ▸ mem_image_of_mem r (mem_univ j))).choose_spec.2
     rw [← hr0Adj, hi, hj, hrAdj]
   · intro τ hτ
     have hτA := (mem_filter.1 hτ).2
     refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, fun i j => ?_⟩, ?_⟩
     · simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
       rw [hr0Adj, hτA]
     · rw [← hr0S]
       ext x; simp only [mem_image, mem_univ, true_and, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
       exact ⟨fun ⟨i, hi⟩ => ⟨τ i, hi⟩, fun ⟨j, hj⟩ => ⟨τ.symm j, by simpa using hj⟩⟩
   · intro r hr
     rcases mem_filter.1 hr with ⟨_, hrS⟩
     apply Function.Embedding.ext; intro i
     simp only [hrS, ↓reduceDIte, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.ofBijective_apply]
     exact (mem_image.1 (hr0S.symm ▸ hrS ▸ mem_image_of_mem r (mem_univ i))).choose_spec.2
   · intro τ hτ
     have himg : Finset.univ.image (τ.toEmbedding.trans r0) = S := by
       rw [← hr0S]
       ext x; simp only [mem_image, mem_univ, true_and, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
       exact ⟨fun ⟨i, hi⟩ => ⟨τ i, hi⟩, fun ⟨j, hj⟩ => ⟨τ.symm j, by simpa using hj⟩⟩
     ext i
     simp only [himg, ↓reduceDIte, Equiv.ofBijective_apply]
     have hi := (mem_image.1 (hr0S.symm ▸ himg ▸ mem_image_of_mem (τ.toEmbedding.trans r0) (mem_univ i))).choose_spec.2
     exact congrArg Fin.val (r0.injective hi)
   · intro r hr
     rcases mem_filter.1 hr with ⟨_, hrS⟩
     congr 1
     apply Function.Embedding.ext; intro i
     simp only [hrS, ↓reduceDIte, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.ofBijective_apply]
     exact ((mem_image.1 (hr0S.symm ▸ hrS ▸ mem_image_of_mem r (mem_univ i))).choose_spec.2).symm
private lemma isAut_mul {s : ℕ} {σ : SimpleGraph (Fin s)} {τ ρ : Equiv.Perm (Fin s)}
   (hτ : isAut σ τ) (hρ : isAut σ ρ) : isAut σ (τ * ρ) := by
 intro i j; simp only [Equiv.Perm.mul_apply]; rw [hτ, hρ]
private lemma isAut_inv {s : ℕ} {σ : SimpleGraph (Fin s)} {τ : Equiv.Perm (Fin s)}
   (hτ : isAut σ τ) : isAut σ τ⁻¹ := by
 intro i j
 have := hτ (τ⁻¹ i) (τ⁻¹ j)
 simpa using this.symm
private def evalNat {α : Type} (n : Nat) (k : Nat → α) : α :=
 Nat.rec (k 0) (fun n' _ => k (Nat.succ n')) n
private lemma evalNat_eq {α : Type} (n : Nat) (k : Nat → α) : evalNat n k = k n := by
 cases n <;> rfl
private def tb (h k m i : Nat) : Nat := Nat.mod (Nat.shiftRight h (Nat.mul k i)) m
private def ti (h k m o i : Nat) : Int := Int.subNatNat (Nat.mod (Nat.shiftRight h (Nat.mul k i)) m) o
private def adj8 (g i j : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight g (Nat.add (Nat.mul 8 i) j)) 1) 1
private def graphOfNat (n : Nat) (g : Nat) : SimpleGraph (Fin n) where
 Adj i j := i ≠ j ∧ (adj8 g i.val j.val = true ∨ adj8 g j.val i.val = true)
 symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
 loopless := ⟨fun _ h => h.1 rfl⟩
private def isSymLoopless (n g : Nat) : Bool :=
 (List.range n).all fun i => !adj8 g i i &&
   (List.range n).all fun j => adj8 g i j == adj8 g j i
private lemma graphOfNat_adj_iff {n g : Nat} (hsym : isSymLoopless n g = true)
   (i j : Fin n) : (graphOfNat n g).Adj i j ↔ adj8 g i.val j.val = true := by
 unfold isSymLoopless at hsym
 simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hsym
 have hii := (hsym i.val i.isLt).1
 have hij := (hsym i.val i.isLt).2 j.val j.isLt
 constructor
 · rintro ⟨_, h | h⟩
   · exact h
   · rw [hij]; exact h
 · intro h
   refine ⟨fun heq => ?_, Or.inl h⟩
   subst heq; rw [hii] at h; exact Bool.false_ne_true h
private lemma sum_pow2_bit {k : ℕ} (f : Fin k → Bool) (u : Fin k) :
   ((∑ i : Fin k, if f i then 2 ^ i.val else 0) / 2 ^ u.val) % 2 = if f u then 1 else 0 := by
 have hsplit : (∑ i : Fin k, if f i then 2 ^ i.val else 0) =
     (∑ i ∈ univ.filter (fun i : Fin k => i.val < u.val), if f i then 2 ^ i.val else 0) +
     (if f u then 2 ^ u.val else 0) +
     (∑ i ∈ univ.filter (fun i : Fin k => u.val < i.val), if f i then 2 ^ i.val else 0) := by
   have h1 := (Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin k)) (fun i : Fin k => i.val < u.val)
     (fun i => if f i then 2 ^ i.val else 0)).symm
   rw [h1]
   have h2 : univ.filter (fun i : Fin k => ¬ i.val < u.val) =
       insert u (univ.filter (fun i : Fin k => u.val < i.val)) := by
     ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
   rw [h2, sum_insert (by simp), ← add_assoc]
 have hlo : (∑ i ∈ univ.filter (fun i : Fin k => i.val < u.val), if f i then 2 ^ i.val else 0) < 2 ^ u.val := by
   calc _ ≤ ∑ i ∈ univ.filter (fun i : Fin k => i.val < u.val), 2 ^ i.val := by
           refine sum_le_sum fun i _ => ?_; split_ifs <;> simp
     _ = ∑ m ∈ Finset.range u.val, 2 ^ m := by
           refine Finset.sum_nbij' (fun i => i.val) (fun m => if h : m < k then ⟨m, h⟩ else u) ?_ ?_ ?_ ?_ ?_
           · intro i hi; exact mem_range.2 (mem_filter.1 hi).2
           · intro m hm; have hu := u.isLt; have hmk : m < k := by have := mem_range.1 hm; omega
             simp [hmk]; exact mem_range.1 hm
           · intro i _; simp [i.isLt]
           · intro m hm; have hu := u.isLt; have hmk : m < k := by have := mem_range.1 hm; omega
             simp [hmk]
           · intro _ _; rfl
     _ < 2 ^ u.val := by
           have h1 := Nat.geomSum_eq (by decide : 2 ≤ 2) u.val; simp at h1
           have h2 : 1 ≤ 2 ^ u.val := Nat.one_le_two_pow; omega
 have hhi : ∃ q, (∑ i ∈ univ.filter (fun i : Fin k => u.val < i.val), if f i then 2 ^ i.val else 0) =
     2 * 2 ^ u.val * q := by
   have hdvd : ∀ i ∈ univ.filter (fun i : Fin k => u.val < i.val),
       2 * 2 ^ u.val ∣ (if f i then 2 ^ i.val else 0) := by
     intro i hi; split_ifs
     · have hlt : u.val + 1 ≤ i.val := (mem_filter.1 hi).2
       refine ⟨2 ^ (i.val - (u.val + 1)), ?_⟩
       rw [mul_comm 2, ← pow_succ, ← pow_add, Nat.add_sub_of_le hlt]
     · exact dvd_zero _
   exact Finset.dvd_sum hdvd
 rcases hhi with ⟨q, hq⟩
 rw [hsplit, hq]
 set lo := ∑ i ∈ univ.filter (fun i : Fin k => i.val < u.val), if f i then 2 ^ i.val else 0
 have hpos : 0 < 2 ^ u.val := by positivity
 cases hfu : f u
 · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
   have heq : lo + 2 * 2 ^ u.val * q = lo + 2 ^ u.val * (2 * q) := by ring
   rw [heq, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlo, zero_add]; omega
 · simp only [↓reduceIte]
   have heq : lo + 2 ^ u.val + 2 * 2 ^ u.val * q = lo + 2 ^ u.val * (2 * q + 1) := by ring
   rw [heq, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlo, zero_add]; omega
private lemma bad24_even (H : SimpleGraph (Fin 24)) (c : Fin 24 → Bool) :
   2 ∣ bad24 H c := by
 let K : SimpleGraph (Fin 24) :=
   { Adj := fun u v => H.Adj u v ∧ c u = c v
     symm := ⟨fun _ _ h => ⟨(H.adj_comm _ _).1 h.1, h.2.symm⟩⟩
     loopless := ⟨fun _ h => H.loopless.irrefl _ h.1⟩ }
 have hsum : bad24 H c = 2 * K.edgeFinset.card := by
   rw [← K.sum_degrees_eq_twice_card_edges]
   unfold bad24
   refine sum_congr rfl fun u _ => ?_
   rw [← K.card_neighborFinset_eq_degree, Finset.sum_boole, Nat.cast_id]
   congr 1; ext v; simp [K, SimpleGraph.mem_neighborFinset]
 rw [hsum]; exact dvd_mul_right _ _
private lemma symm_cut6_eq (G : SimpleGraph (Fin 8)) (R : SimpleGraph (Fin 6))
   (P : Fin 6 → ℤ) (P_out : (Fin 6 → Bool) → ℤ) :
   (∑ π : Equiv.Perm (Fin 8), F_cut6 R P P_out (G.comap π)) =
     ∑ r ∈ (univ : Finset (Fin 6 ↪ Fin 8)).filter
         (fun r => ∀ i j : Fin 6, G.Adj (r i) (r j) ↔ R.Adj i j),
       ∑ x ∈ (univ.image r)ᶜ, ∑ y ∈ ((univ.image r)ᶜ).erase x,
         ((if G.Adj x y then 306 * wPair (P_out (fun i => decide (G.Adj x (r i))))
             (P_out (fun i => decide (G.Adj y (r i)))) else 0) +
          (∑ i : Fin 6, if G.Adj (r i) x then
             36 * wPair (P i) (P_out (fun j => decide (G.Adj x (r j)))) else 0) +
          (∑ i : Fin 6, ∑ j : Fin 6, if R.Adj i j then wPair (P i) (P j) else 0) - 64 * 48) := by
 have hperm : (∑ π : Equiv.Perm (Fin 8), F_cut6 R P P_out (G.comap π)) =
     ∑ g : Fin 8 ↪ Fin 8, F_cut6 R P P_out (G.comap g) :=
   Fintype.sum_equiv permEquivEmb8 _ _ (fun _ => rfl)
 rw [hperm]
 have hsp := Fintype.sum_equiv (emb8Split6 (N := 8))
   (fun g : Fin 8 ↪ Fin 8 => F_cut6 R P P_out (G.comap g))
   (fun q => F_cut6 R P P_out (G.comap (emb8Split6.symm q)))
   (fun g => by simp)
 rw [hsp, Fintype.sum_sigma, Finset.sum_filter]
 refine sum_congr rfl fun r _ => ?_
 rw [Fintype.sum_sigma]
 by_cases hR : ∀ i j : Fin 6, G.Adj (r i) (r j) ↔ R.Adj i j
 · rw [if_pos hR]
   rw [← Finset.sum_coe_sort (s := (univ.image r)ᶜ)]
   refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun x => by simp) _ _ fun x => ?_
   simp only [Equiv.subtypeEquivRight_apply_coe]
   rw [← Finset.sum_coe_sort (s := ((univ.image r)ᶜ).erase x.1)]
   refine sum_congr rfl fun y _ => ?_
   have hmR : matchesR (G.comap (emb8Split6.symm ⟨r, x, y⟩)) R := by
     intro i j
     simp only [comap_adj, emb8Split6, Equiv.coe_fn_symm_mk, Function.Embedding.coeFn_mk,
       i.isLt, j.isLt, ↓reduceDIte]
     exact hR i j
   unfold F_cut6
   rw [if_pos hmR]
   unfold mask6
   have h6 : (6 : Fin 8).val < 6 ↔ False := by decide
   have h66 : (6 : Fin 8).val = 6 ↔ True := by decide
   have h7 : (7 : Fin 8).val < 6 ↔ False := by decide
   have h76 : (7 : Fin 8).val = 6 ↔ False := by decide
   simp only [comap_adj, emb8Split6, Equiv.coe_fn_symm_mk, Function.Embedding.coeFn_mk,
     Fin.isLt, ↓reduceDIte, Fin.eta, h6, h66, h7, h76, ↓reduceIte]
 · rw [if_neg hR]
   refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
   have hnot : ¬ matchesR (G.comap (emb8Split6.symm ⟨r, x, y⟩)) R := by
     intro hm; apply hR; intro i j
     simpa only [comap_adj, emb8Split6, Equiv.coe_fn_symm_mk, Function.Embedding.coeFn_mk,
       i.isLt, j.isLt, ↓reduceDIte] using hm i j
   simp [F_cut6, hnot]
private lemma sum_pair_offdiag {α : Type*} [DecidableEq α] {u v : α} (huv : u ≠ v) (f : α → α → ℤ) :
   (∑ x ∈ ({u, v} : Finset α), ∑ y ∈ ({u, v} : Finset α).erase x, f x y) = f u v + f v u := by
 rw [Finset.sum_pair huv]
 have h1 : ({u, v} : Finset α).erase u = {v} := by
   ext x; simp only [mem_erase, mem_insert, mem_singleton]; constructor
   · rintro ⟨hxu, rfl | rfl⟩; exact absurd rfl hxu; rfl
   · rintro rfl; exact ⟨huv.symm, Or.inr rfl⟩
 have h2 : ({u, v} : Finset α).erase v = {u} := by
   ext x; simp only [mem_erase, mem_insert, mem_singleton]; constructor
   · rintro ⟨hxv, rfl | rfl⟩; rfl; exact absurd rfl hxv
   · rintro rfl; exact ⟨huv, Or.inl rfl⟩
 rw [h1, h2, sum_singleton, sum_singleton]
private def decPerm (code i : Nat) : Nat := (code / (2 ^ (3 * i))) % 8
private def packListPerm : List Nat → Nat
 | [] => 0
 | x :: xs => x + 8 * packListPerm xs
private lemma decPerm_packListPerm (l : List Nat) (hlt : ∀ x ∈ l, x < 8) :
   ∀ i < l.length, decPerm (packListPerm l) i = l[i]! := by
 induction l with
 | nil => intro i hi; simp at hi
 | cons x xs ih =>
   intro i hi
   cases i with
   | zero =>
     have hx : x < 8 := hlt x (List.mem_cons_self ..)
     unfold decPerm packListPerm
     simp only [mul_zero, pow_zero, Nat.div_one, List.getElem!_cons_zero]
     omega
   | succ i' =>
     have hx : x < 8 := hlt x (List.mem_cons_self ..)
     have hxs : ∀ y ∈ xs, y < 8 := fun y hy => hlt y (List.mem_cons_of_mem _ hy)
     have hi' : i' < xs.length := by simpa using hi
     have hdiv : (x + 8 * packListPerm xs) / (2 ^ (3 * (i' + 1))) =
         packListPerm xs / (2 ^ (3 * i')) := by
       have hpow : 2 ^ (3 * (i' + 1)) = 8 * 2 ^ (3 * i') := by ring
       rw [hpow, ← Nat.div_div_eq_div_mul]
       congr 1
       rw [Nat.add_mul_div_left _ _ (by decide : 0 < 8), Nat.div_eq_of_lt hx, zero_add]
     unfold decPerm packListPerm
     rw [hdiv]
     simpa [decPerm] using ih hxs i' hi'
private lemma packListPerm_decPerm_eq (s code : Nat) (hbd : code < 2 ^ (3 * s)) :
   packListPerm ((List.range s).map (decPerm code)) = code := by
 induction s generalizing code with
 | zero => simp at hbd; simp [packListPerm, hbd]
 | succ s' ih =>
   have hpow : 2 ^ (3 * (s' + 1)) = 8 * 2 ^ (3 * s') := by ring
   have hq : code / 8 < 2 ^ (3 * s') := by omega
   have hmap : (List.range (s' + 1)).map (decPerm code) =
       (code % 8) :: (List.range s').map (decPerm (code / 8)) := by
     rw [List.range_succ_eq_map, List.map_cons, List.map_map]
     congr 1
     · unfold decPerm; simp
     · refine List.map_congr_left fun i _ => ?_
       simp only [Function.comp_apply, decPerm]
       have hp : 2 ^ (3 * (i + 1)) = 8 * 2 ^ (3 * i) := by ring
       rw [hp, ← Nat.div_div_eq_div_mul]
   rw [hmap, packListPerm, ih (code / 8) hq]
   omega
private def isPermPack (s code : Nat) : Bool :=
 (code < 2 ^ (3 * s)) &&
 (List.range s).all fun i =>
   evalNat (decPerm code i) fun pi => (pi < s) &&
     (List.range i).all fun j => pi != decPerm code j
private def isAutPack (s g code : Nat) : Bool :=
 (List.range s).all fun i =>
   evalNat (decPerm code i) fun pi =>
     (List.range i).all fun j => adj8 g pi (decPerm code j) == adj8 g i j
private def isAutList (s g : Nat) (p : List Nat) : Bool :=
 (List.range s).all fun i =>
   (List.range i).all fun j => adj8 g p[i]! p[j]! == adj8 g i j
private lemma elem_eq_true_iff (x : Nat) (l : List Nat) : l.elem x = true ↔ x ∈ l := by
 induction l with
 | nil => simp [List.elem]
 | cons a as ih =>
   simp only [List.elem, List.mem_cons]
   by_cases h : x = a
   · subst h; simp
   · have hne : (x == a) = false := beq_false_of_ne h
     simp [hne, h]
private def listNodup : List Nat → Bool
 | [] => true
 | x :: xs => !xs.elem x && listNodup xs
private lemma listNodup_sound : ∀ L : List Nat, listNodup L = true → L.Nodup
 | [], _ => List.nodup_nil
 | x :: xs, h => by
   unfold listNodup at h
   simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
   have hnot : x ∉ xs := fun hm => by rw [(elem_eq_true_iff x xs).2 hm] at h; exact Bool.false_ne_true h.1.symm
   exact List.nodup_cons.2 ⟨hnot, listNodup_sound xs h.2⟩
private def insAll (x : Nat) : List Nat → List (List Nat)
 | [] => [[x]]
 | y :: ys => (x :: y :: ys) :: (insAll x ys).map (y :: ·)
private def permsC : List Nat → List (List Nat)
 | [] => [[]]
 | x :: xs => (permsC xs).flatMap (insAll x)
private lemma insAll_mem (x : Nat) : ∀ (a b : List Nat), a ++ x :: b ∈ insAll x (a ++ b)
 | [], b => by cases b <;> simp [insAll]
 | y :: ys, b => by
   simp only [List.cons_append, insAll, List.mem_cons, List.mem_map]
   right; exact ⟨ys ++ x :: b, insAll_mem x ys b, rfl⟩
private lemma mem_permsC_of_perm : ∀ {l1 l2 : List Nat}, l1.Perm l2 → l1 ∈ permsC l2
 | l1, [], h => by rw [List.perm_nil.1 h]; simp [permsC]
 | l1, x :: xs, h => by
   have hx : x ∈ l1 := h.symm.subset (List.mem_cons_self ..)
   obtain ⟨a, b, rfl⟩ := List.append_of_mem hx
   have hsub : (a ++ b).Perm xs := (List.perm_cons x).1 (List.perm_middle.symm.trans h)
   exact List.mem_flatMap.2 ⟨a ++ b, mem_permsC_of_perm hsub, insAll_mem x a b⟩
private def autListOk (s g : Nat) (L : List Nat) : Bool :=
 listNodup L &&
 (L.all fun c => isPermPack s c && isAutPack s g c) &&
 ((permsC (List.range s)).all fun p => !isAutList s g p || L.elem (packListPerm p))
private noncomputable def permOfCode {s : ℕ} (c : ℕ) : Equiv.Perm (Fin s) :=
 if h : isPermPack s c = true then
   have hlt : ∀ i : Fin s, decPerm c i.val < s := fun i => by
     unfold isPermPack at h
     simp only [evalNat_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range,
       decide_eq_true_eq] at h
     exact (h.2 i.val i.isLt).1
   Equiv.ofBijective (fun i : Fin s => ⟨decPerm c i.val, hlt i⟩)
     (Finite.injective_iff_bijective.1 fun a b hab => by
       unfold isPermPack at h
       simp only [evalNat_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, bne_iff_ne,
         decide_eq_true_eq] at h
       have hv : decPerm c a.val = decPerm c b.val := congrArg Fin.val hab
       rcases lt_trichotomy a.val b.val with hlt' | heq | hlt'
       · exact absurd hv.symm ((h.2 b.val b.isLt).2 a.val hlt')
       · exact Fin.ext heq
       · exact absurd hv ((h.2 a.val a.isLt).2 b.val hlt'))
 else Equiv.refl _
private lemma permOfCode_val {s c : ℕ} (h : isPermPack s c = true) (i : Fin s) :
   (permOfCode (s := s) c i).val = decPerm c i.val := by
 unfold permOfCode; simp only [h, ↓reduceDIte, Equiv.ofBijective_apply]
private lemma sum_aut_eq_list {s g : ℕ} (hs : s ≤ 8) (hsym : isSymLoopless s g = true)
   (L : List ℕ) (hok : autListOk s g L = true) (f : Equiv.Perm (Fin s) → ℤ) :
   (∑ τ ∈ (univ : Finset (Equiv.Perm (Fin s))).filter (isAut (graphOfNat s g)), f τ) =
     (L.map fun c => f (permOfCode c)).sum := by
 unfold autListOk at hok
 simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
   elem_eq_true_iff] at hok
 obtain ⟨⟨hnodup_b, hL_ok⟩, hcov⟩ := hok
 have hnodup : L.Nodup := listNodup_sound L hnodup_b
 rw [← List.sum_toFinset _ hnodup]
 have hsymG : ∀ a b : Nat, a < s → b < s → adj8 g a b = adj8 g b a := by
   unfold isSymLoopless at hsym
   simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hsym
   intro a b ha hb; exact (hsym a ha).2 b hb
 have hlooG : ∀ a : Nat, a < s → adj8 g a a = false := by
   unfold isSymLoopless at hsym
   simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true'] at hsym
   intro a ha; exact (hsym a ha).1
 let enc : Equiv.Perm (Fin s) → ℕ := fun τ =>
   packListPerm ((List.finRange s).map fun i => (τ i).val)
 have hinv_enc : ∀ τ : Equiv.Perm (Fin s), permOfCode (enc τ) = τ := by
   intro τ; ext i
   have hlt : ∀ x ∈ (List.finRange s).map (fun j : Fin s => (τ j).val), x < 8 := by
     intro x hx; rcases List.mem_map.1 hx with ⟨j, _, rfl⟩; have := (τ j).isLt; omega
   have hlen : ((List.finRange s).map (fun j : Fin s => (τ j).val)).length = s := by simp
   have hdec : ∀ (k : ℕ) (hk : k < s), decPerm (enc τ) k = (τ ⟨k, hk⟩).val := by
     intro k hk
     have := decPerm_packListPerm _ hlt k (by rw [hlen]; exact hk)
     simpa [enc, hk] using this
   have hpk : isPermPack s (enc τ) = true := by
     unfold isPermPack
     simp only [evalNat_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, bne_iff_ne,
       decide_eq_true_eq]
     refine ⟨?_, fun a ha => ⟨by rw [hdec a ha]; exact (τ ⟨a, ha⟩).isLt, fun b hb => ?_⟩⟩
     · have hbd : ∀ l : List Nat, (∀ x ∈ l, x < 8) → packListPerm l < 2 ^ (3 * l.length) := by
         intro l; induction l with
         | nil => intro _; simp [packListPerm]
         | cons x xs ihl =>
           intro hxl
           have hx : x < 8 := hxl x (List.mem_cons_self ..)
           have hxs := ihl (fun y hy => hxl y (List.mem_cons_of_mem _ hy))
           have hp : 2 ^ (3 * (xs.length + 1)) = 8 * 2 ^ (3 * xs.length) := by ring
           simp only [packListPerm, List.length_cons, hp]; omega
       simpa [enc, hlen] using hbd _ hlt
     · rw [hdec a ha, hdec b (by omega)]
       intro heq; have := congrArg Fin.val (τ.injective (Fin.ext heq)); simp at this; omega
   rw [permOfCode_val hpk, hdec i.val i.isLt]
 refine Finset.sum_nbij' enc permOfCode ?_ ?_ ?_ ?_ ?_
 · intro τ hτ
   have hτAut := (mem_filter.1 hτ).2
   let p : List ℕ := (List.finRange s).map fun i => (τ i).val
   have hperm : p.Perm (List.range s) := by
     have h1 : ((List.finRange s).map fun i : Fin s => i.val) = List.range s :=
       List.ext_getElem (by simp) (by simp)
     rw [← h1]
     have h2 : ((List.finRange s).map τ).Perm (List.finRange s) := by
       refine (List.perm_ext_iff_of_nodup ?_ (List.nodup_finRange s)).2 fun x => ?_
       · exact (List.nodup_finRange s).map τ.injective
       · simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
         exact ⟨τ.symm x, by simp⟩
     have h3 := h2.map Fin.val
     rw [List.map_map] at h3
     exact h3
   have hmem_p : p ∈ permsC (List.range s) := mem_permsC_of_perm hperm
   have haut_p : isAutList s g p = true := by
     unfold isAutList
     simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
     intro i hi j hj
     have hj' : j < s := by omega
     have hpi : p[i]! = (τ ⟨i, hi⟩).val := by simp [p, hi]
     have hpj : p[j]! = (τ ⟨j, hj'⟩).val := by simp [p, hj']
     rw [hpi, hpj]
     have hiff := hτAut ⟨i, hi⟩ ⟨j, hj'⟩
     rw [graphOfNat_adj_iff hsym, graphOfNat_adj_iff hsym] at hiff
     cases h1 : adj8 g (τ ⟨i, hi⟩).val (τ ⟨j, hj'⟩).val <;>
       cases h2 : adj8 g i j <;> simp_all
   rcases hcov p hmem_p with hne | hmemL
   · exact absurd haut_p (by rw [hne]; decide)
   · exact List.mem_toFinset.2 hmemL
 · intro c hc
   obtain ⟨hpc, hac⟩ := hL_ok c (List.mem_toFinset.1 hc)
   refine mem_filter.2 ⟨mem_univ _, fun i j => ?_⟩
   rw [graphOfNat_adj_iff hsym, graphOfNat_adj_iff hsym, permOfCode_val hpc, permOfCode_val hpc]
   unfold isAutPack at hac
   simp only [evalNat_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at hac
   have hlt_i : decPerm c i.val < s := by
     rw [← permOfCode_val hpc]; exact (permOfCode (s := s) c i).isLt
   have hlt_j : decPerm c j.val < s := by
     rw [← permOfCode_val hpc]; exact (permOfCode (s := s) c j).isLt
   rcases lt_trichotomy i.val j.val with hij | hij | hij
   · rw [hsymG _ _ hlt_i hlt_j, hac j.val j.isLt i.val hij, hsymG j.val i.val j.isLt i.isLt]
   · have : i = j := Fin.ext hij; subst this
     simp [hlooG _ hlt_i, hlooG _ i.isLt]
   · rw [hac i.val i.isLt j.val hij]
 · intro τ _; exact hinv_enc τ
 · intro c hc
   obtain ⟨hpc, _⟩ := hL_ok c (List.mem_toFinset.1 hc)
   have hbd : c < 2 ^ (3 * s) := by
     unfold isPermPack at hpc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hpc; exact hpc.1
   have hlist : ((List.finRange s).map fun i : Fin s => (permOfCode (s := s) c i).val) =
       (List.range s).map (decPerm c) := by
     refine List.ext_getElem (by simp) fun i h1 h2 => ?_
     simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
     exact permOfCode_val hpc ⟨i, by simpa using h1⟩
   simp only [enc, hlist]
   exact packListPerm_decPerm_eq s c hbd
 · intro τ _; rw [hinv_enc τ]
private noncomputable def fk0N {N : ℕ} (G : SimpleGraph (Fin N)) (A : Finset (Fin N)) : ℕ :=
 ((∑ u ∈ A, ∑ v ∈ A, if G.Adj u v then 1 else 0) / 2) * 4 +
   A.sup (fun u => ∑ v ∈ A, if G.Adj u v then 1 else 0)
private lemma fk0N_comap {N M : ℕ} (G : SimpleGraph (Fin N)) (g : Fin M ↪ Fin N)
   (A : Finset (Fin M)) : fk0N (G.comap g) A = fk0N G (A.image g) := by
 unfold fk0N
 have hdeg : ∀ u : Fin M, (∑ v ∈ A.image g, if G.Adj (g u) v then 1 else 0) =
     ∑ v ∈ A, if (G.comap g).Adj u v then 1 else 0 := fun u => by
   rw [Finset.sum_image (fun a _ b _ h => g.injective h)]; rfl
 have he : (∑ u ∈ A.image g, ∑ v ∈ A.image g, if G.Adj u v then 1 else 0) =
     ∑ u ∈ A, ∑ v ∈ A, if (G.comap g).Adj u v then 1 else 0 := by
   rw [Finset.sum_image (fun a _ b _ h => g.injective h)]
   exact sum_congr rfl fun u _ => hdeg u
 rw [he, Finset.sup_image]
 congr 1
 exact Finset.sup_congr rfl fun u _ => (hdeg u).symm
private def pack12 : List ℕ → ℕ
 | [] => 0
 | x :: xs => pack12 xs * 12 + x
private noncomputable def fk2N {N : ℕ} (G : SimpleGraph (Fin N)) (r : Fin 2 ↪ Fin N)
   (A : Finset (Fin N)) : ℕ :=
 pack12 ((A.val.map fun u =>
   ((if G.Adj u (r 0) then 1 else 0) + 2 * (if G.Adj u (r 1) then 1 else 0)) * 3 +
     (∑ v ∈ A, if G.Adj u v then 1 else 0)).sort (· ≤ ·)).reverse
private lemma fk2N_comap {N M : ℕ} (G : SimpleGraph (Fin N)) (g : Fin M ↪ Fin N)
   (r : Fin 2 ↪ Fin M) (A : Finset (Fin M)) :
   fk2N (G.comap g) r A = fk2N G (r.trans g) (A.image g) := by
 unfold fk2N
 congr 2
 have himg : (A.image g).val = A.val.map g :=
   Finset.image_val_of_injOn (fun a _ b _ h => g.injective h)
 rw [himg, Multiset.map_map]
 refine congrArg (fun m => Multiset.sort m (· ≤ ·)) ?_
 refine Multiset.map_congr rfl fun u _ => ?_
 simp only [Function.comp_apply, Function.Embedding.trans_apply, comap_adj]
 rw [Finset.sum_image (fun a _ b _ h => g.injective h)]
private def pack16 : List ℕ → ℕ
 | [] => 0
 | x :: xs => pack16 xs * 16 + x
private noncomputable def fk4N {N : ℕ} (G : SimpleGraph (Fin N)) (r : Fin 4 ↪ Fin N)
   (A : Finset (Fin N)) : ℕ :=
 ((∑ u ∈ A, ∑ v ∈ A, if G.Adj u v then 1 else 0) / 2) * 256 +
   pack16 ((A.val.map fun u =>
     ∑ i : Fin 4, if G.Adj u (r i) then 2 ^ i.val else 0).sort (· ≤ ·)).reverse
private lemma fk4N_comap {N M : ℕ} (G : SimpleGraph (Fin N)) (g : Fin M ↪ Fin N)
   (r : Fin 4 ↪ Fin M) (A : Finset (Fin M)) :
   fk4N (G.comap g) r A = fk4N G (r.trans g) (A.image g) := by
 unfold fk4N
 have he : (∑ u ∈ A.image g, ∑ v ∈ A.image g, if G.Adj u v then 1 else 0) =
     ∑ u ∈ A, ∑ v ∈ A, if (G.comap g).Adj u v then 1 else 0 := by
   rw [Finset.sum_image (fun a _ b _ h => g.injective h)]
   exact sum_congr rfl fun u _ => Finset.sum_image (fun a _ b _ h => g.injective h)
 rw [he]
 congr 3
 have himg : (A.image g).val = A.val.map g :=
   Finset.image_val_of_injOn (fun a _ b _ h => g.injective h)
 rw [himg, Multiset.map_map]
 rfl
private noncomputable def fk6N {N : ℕ} (G : SimpleGraph (Fin N)) (r : Fin 6 ↪ Fin N)
   (A : Finset (Fin N)) : ℕ :=
 ∑ u ∈ A, ∑ i : Fin 6, if G.Adj u (r i) then 2 ^ i.val else 0
private lemma fk6N_comap {N M : ℕ} (G : SimpleGraph (Fin N)) (g : Fin M ↪ Fin N)
   (r : Fin 6 ↪ Fin M) (A : Finset (Fin M)) :
   fk6N (G.comap g) r A = fk6N G (r.trans g) (A.image g) := by
 unfold fk6N
 rw [Finset.sum_image (fun a _ b _ h => g.injective h)]
 rfl
private def swapCode2 (t : ℕ) : ℕ := ((t / 3) / 2 + 2 * ((t / 3) % 2)) * 3 + (t % 3)
private def sort3Nat (a b c : ℕ) : ℕ × ℕ × ℕ :=
 if a ≤ b then
   if b ≤ c then (a, b, c)
   else if a ≤ c then (a, c, b)
   else (c, a, b)
 else
   if a ≤ c then (b, a, c)
   else if b ≤ c then (b, c, a)
   else (c, b, a)
private lemma multiset_sort_triple (x y z : ℕ) :
   (({x, y, z} : Multiset ℕ).sort (· ≤ ·)) =
     let p := sort3Nat x y z; [p.1, p.2.1, p.2.2] := by
 have hps : ({x, y, z} : Multiset ℕ) = ↑(let p := sort3Nat x y z; [p.1, p.2.1, p.2.2]) ∧
     (let p := sort3Nat x y z; [p.1, p.2.1, p.2.2]).Pairwise (· ≤ ·) := by
   dsimp only
   unfold sort3Nat
   by_cases h1 : x ≤ y <;> by_cases h2 : y ≤ z <;> by_cases h3 : x ≤ z
   · simp only [h1, h2, ↓reduceIte]
     refine ⟨by ext k; simp only [Multiset.insert_eq_cons, Multiset.coe_count, Multiset.count_cons, Multiset.count_singleton, List.count_cons, List.count_nil, beq_iff_eq]; by_cases hx : x = k <;> by_cases hy : y = k <;> by_cases hz : z = k <;> simp_all [eq_comm], ?_⟩
     simp; exact ⟨⟨by omega, by omega⟩, by omega⟩
   · omega
   · simp only [h1, h2, h3, ↓reduceIte]
     refine ⟨by ext k; simp only [Multiset.insert_eq_cons, Multiset.coe_count, Multiset.count_cons, Multiset.count_singleton, List.count_cons, List.count_nil, beq_iff_eq]; by_cases hx : x = k <;> by_cases hy : y = k <;> by_cases hz : z = k <;> simp_all [eq_comm], ?_⟩
     simp; exact ⟨⟨by omega, by omega⟩, by omega⟩
   · simp only [h1, h2, h3, ↓reduceIte]
     refine ⟨by ext k; simp only [Multiset.insert_eq_cons, Multiset.coe_count, Multiset.count_cons, Multiset.count_singleton, List.count_cons, List.count_nil, beq_iff_eq]; by_cases hx : x = k <;> by_cases hy : y = k <;> by_cases hz : z = k <;> simp_all [eq_comm], ?_⟩
     simp; exact ⟨⟨by omega, by omega⟩, by omega⟩
   · simp only [h1, h3, ↓reduceIte]
     refine ⟨by ext k; simp only [Multiset.insert_eq_cons, Multiset.coe_count, Multiset.count_cons, Multiset.count_singleton, List.count_cons, List.count_nil, beq_iff_eq]; by_cases hx : x = k <;> by_cases hy : y = k <;> by_cases hz : z = k <;> simp_all [eq_comm], ?_⟩
     simp; exact ⟨⟨by omega, by omega⟩, by omega⟩
   · simp only [h1, h2, h3, ↓reduceIte]
     refine ⟨by ext k; simp only [Multiset.insert_eq_cons, Multiset.coe_count, Multiset.count_cons, Multiset.count_singleton, List.count_cons, List.count_nil, beq_iff_eq]; by_cases hx : x = k <;> by_cases hy : y = k <;> by_cases hz : z = k <;> simp_all [eq_comm], ?_⟩
     simp; exact ⟨⟨by omega, by omega⟩, by omega⟩
   · omega
   · simp only [h1, h2, h3, ↓reduceIte]
     refine ⟨by ext k; simp only [Multiset.insert_eq_cons, Multiset.coe_count, Multiset.count_cons, Multiset.count_singleton, List.count_cons, List.count_nil, beq_iff_eq]; by_cases hx : x = k <;> by_cases hy : y = k <;> by_cases hz : z = k <;> simp_all [eq_comm], ?_⟩
     simp; exact ⟨⟨by omega, by omega⟩, by omega⟩
 rw [hps.1, Multiset.coe_sort]
 exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
   (List.pairwise_mergeSort' _ _) hps.2 (List.mergeSort_perm _ _)
private def actKey2 (τ : Equiv.Perm (Fin 2)) (fk : ℕ) : ℕ :=
 if τ 0 = 0 then fk
 else
   let t0 := (fk / 144) % 12
   let t1 := (fk / 12) % 12
   let t2 := fk % 12
   let p := sort3Nat (swapCode2 t0) (swapCode2 t1) (swapCode2 t2)
   (p.1 * 12 + p.2.1) * 12 + p.2.2
private lemma fk2N_triple_eq {N : ℕ} (G : SimpleGraph (Fin N)) (r : Fin 2 ↪ Fin N)
   {u v w : Fin N} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
   let A : Finset (Fin N) := {u, v, w}
   let c (x : Fin N) :=
     ((if G.Adj x (r 0) then 1 else 0) + 2 * (if G.Adj x (r 1) then 1 else 0)) * 3 +
       (∑ y ∈ A, if G.Adj x y then 1 else 0)
   let p := sort3Nat (c u) (c v) (c w)
   fk2N G r A = (p.1 * 12 + p.2.1) * 12 + p.2.2 := by
 unfold fk2N
 have hval : ({u, v, w} : Finset (Fin N)).val = u ::ₘ v ::ₘ {w} := by
   rw [Finset.insert_val_of_notMem (by simp [huv, huw]),
     Finset.insert_val_of_notMem (by simp [hvw]), Finset.singleton_val]
 simp only [hval, Multiset.map_cons, Multiset.map_singleton]
 have hst := multiset_sort_triple
   (((if G.Adj u (r 0) then 1 else 0) + 2 * (if G.Adj u (r 1) then 1 else 0)) * 3 +
     ∑ y ∈ ({u, v, w} : Finset (Fin N)), if G.Adj u y then 1 else 0)
   (((if G.Adj v (r 0) then 1 else 0) + 2 * (if G.Adj v (r 1) then 1 else 0)) * 3 +
     ∑ y ∈ ({u, v, w} : Finset (Fin N)), if G.Adj v y then 1 else 0)
   (((if G.Adj w (r 0) then 1 else 0) + 2 * (if G.Adj w (r 1) then 1 else 0)) * 3 +
     ∑ y ∈ ({u, v, w} : Finset (Fin N)), if G.Adj w y then 1 else 0)
 rw [Multiset.insert_eq_cons, Multiset.insert_eq_cons] at hst
 rw [hst]
 simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, pack12]
 ring
private lemma fk2N_aut {N : ℕ} (G : SimpleGraph (Fin N)) (r : Fin 2 ↪ Fin N)
   (τ : Equiv.Perm (Fin 2)) {A : Finset (Fin N)} (hA : A.card = 3) :
   fk2N G (τ.toEmbedding.trans r) A = actKey2 τ (fk2N G r A) := by
 by_cases h0 : τ 0 = 0
 · have h1 : τ 1 = 1 := by
     have hne : τ 1 ≠ 0 := by rw [← h0]; exact fun h => absurd (τ.injective h) (by decide)
     have hv : (τ 1).val < 2 := (τ 1).isLt
     have hv0 : (τ 1).val ≠ 0 := fun h => hne (Fin.ext h)
     exact Fin.ext (by omega)
   have htr : τ.toEmbedding.trans r = r := by
     ext i; fin_cases i <;> simp [h0, h1]
   simp [actKey2, h0, htr]
 · have h01 : τ 0 = 1 := by
     have hv : (τ 0).val < 2 := (τ 0).isLt
     have hv0 : (τ 0).val ≠ 0 := fun h => h0 (Fin.ext h)
     exact Fin.ext (by omega)
   have h10 : τ 1 = 0 := by
     have hne : τ 1 ≠ τ 0 := fun h => absurd (τ.injective h) (by decide)
     rw [h01] at hne
     have hv : (τ 1).val < 2 := (τ 1).isLt
     have hv1 : (τ 1).val ≠ 1 := fun h => hne (Fin.ext h)
     exact Fin.ext (by omega)
   rcases Finset.card_eq_three.1 hA with ⟨u, v, w, huv, huw, hvw, rfl⟩
   rw [fk2N_triple_eq G (τ.toEmbedding.trans r) huv huw hvw,
     fk2N_triple_eq G r huv huw hvw]
   let S : Finset (Fin N) := {u, v, w}
   let c : Fin N → ℕ := fun x =>
     ((if G.Adj x (r 0) then 1 else 0) + 2 * (if G.Adj x (r 1) then 1 else 0)) * 3 +
       (∑ y ∈ S, if G.Adj x y then 1 else 0)
   have hdeg_le : ∀ x ∈ S, (∑ y ∈ S, if G.Adj x y then 1 else 0) ≤ 2 := by
     intro x hx
     have hcardS : S.card = 3 := by
       rw [card_insert_of_notMem (by simp [huv, huw]), card_insert_of_notMem (by simp [hvw]), card_singleton]
     have hsum : (∑ y ∈ S.erase x, if G.Adj x y then 1 else 0) =
         ∑ y ∈ S, if G.Adj x y then 1 else 0 := by
       have hadd := Finset.add_sum_erase S (fun y => if G.Adj x y then 1 else 0) hx
       simpa [SimpleGraph.irrefl] using hadd
     rw [← hsum]
     calc (∑ y ∈ S.erase x, if G.Adj x y then 1 else 0)
         ≤ ∑ _ ∈ S.erase x, 1 := sum_le_sum fun _ _ => by split_ifs <;> omega
       _ = (S.erase x).card := by simp
       _ = 2 := by rw [card_erase_of_mem hx, hcardS]
   have hclt : ∀ x ∈ S, c x < 12 := by
     intro x hx; have hd := hdeg_le x hx
     simp only [c]; split_ifs <;> omega
   have hswap : ∀ x ∈ S,
       ((if G.Adj x (r (τ 0)) then 1 else 0) + 2 * (if G.Adj x (r (τ 1)) then 1 else 0)) * 3 +
         (∑ y ∈ ({u, v, w} : Finset (Fin N)), if G.Adj x y then 1 else 0) = swapCode2 (c x) := by
     intro x hx; have hd := hdeg_le x hx
     simp only [S] at hd
     rw [h01, h10]; unfold swapCode2; simp only [c, S]
     split_ifs <;> omega
   have hcu : c u < 12 := hclt u (by simp [S])
   have hcv : c v < 12 := hclt v (by simp [S])
   have hcw : c w < 12 := hclt w (by simp [S])
   simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
     hswap u (by simp [S]), hswap v (by simp [S]), hswap w (by simp [S]), actKey2, h0, ↓reduceIte]
   set p := sort3Nat (c u) (c v) (c w)
   have hp_mem : ({p.1, p.2.1, p.2.2} : Multiset ℕ) = {c u, c v, c w} := by
     have hsort := multiset_sort_triple (c u) (c v) (c w)
     have hperm := Multiset.sort_eq (r := (· ≤ ·)) ({c u, c v, c w} : Multiset ℕ)
     rw [hsort] at hperm
     exact hperm
   have hp_lt : p.1 < 12 ∧ p.2.1 < 12 ∧ p.2.2 < 12 := by
     have hmem : ∀ a, a ∈ ({p.1, p.2.1, p.2.2} : Multiset ℕ) → a < 12 := by
       intro a ha; rw [hp_mem] at ha
       simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
       rcases ha with rfl | rfl | rfl <;> assumption
     exact ⟨hmem p.1 (by simp), hmem p.2.1 (by simp), hmem p.2.2 (by simp)⟩
   have ht0 : (((p.1 * 12 + p.2.1) * 12 + p.2.2) / 144) % 12 = p.1 := by omega
   have ht1 : (((p.1 * 12 + p.2.1) * 12 + p.2.2) / 12) % 12 = p.2.1 := by omega
   have ht2 : ((p.1 * 12 + p.2.1) * 12 + p.2.2) % 12 = p.2.2 := by omega
   rw [ht0, ht1, ht2]
   have hmap : ({swapCode2 (c u), swapCode2 (c v), swapCode2 (c w)} : Multiset ℕ) =
       {swapCode2 p.1, swapCode2 p.2.1, swapCode2 p.2.2} := by
     simpa [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton] using
       (congrArg (Multiset.map swapCode2) hp_mem).symm
   have hseq := congrArg (fun m => Multiset.sort m (· ≤ ·)) hmap
   rw [multiset_sort_triple, multiset_sort_triple] at hseq
   simp only [List.cons.injEq, and_true] at hseq
   rw [hseq.1, hseq.2.1, hseq.2.2]
private def permMask4 (τ : Equiv.Perm (Fin 4)) (m : ℕ) : ℕ :=
 ∑ i : Fin 4, if (m / 2 ^ (τ i).val) % 2 = 1 then 2 ^ i.val else 0
private def actKey4 (τ : Equiv.Perm (Fin 4)) (fk : ℕ) : ℕ :=
 let ed := fk / 256
 let a := permMask4 τ ((fk / 16) % 16)
 let b := permMask4 τ (fk % 16)
 ed * 256 + min a b * 16 + max a b
private lemma multiset_sort_pair (x y : ℕ) :
   (({x, y} : Multiset ℕ).sort (· ≤ ·)) = [min x y, max x y] := by
 have hsorted : ([min x y, max x y] : List ℕ).Pairwise (· ≤ ·) := by simp
 have hperm : ({x, y} : Multiset ℕ) = ↑([min x y, max x y] : List ℕ) := by
   by_cases h : x ≤ y
   · simp only [min_eq_left h, max_eq_right h]; rfl
   · have h' : y ≤ x := le_of_not_ge h
     simp only [min_eq_right h', max_eq_left h']
     ext k; simp only [Multiset.insert_eq_cons, Multiset.coe_count, Multiset.count_cons, Multiset.count_singleton, List.count_cons, List.count_nil, beq_iff_eq]
     by_cases hx : x = k <;> by_cases hy : y = k <;> simp_all [eq_comm]
 rw [hperm, Multiset.coe_sort]
 exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
   (List.pairwise_mergeSort' _ _) hsorted (List.mergeSort_perm _ _)
private lemma fk4N_pair_eq {N : ℕ} (G : SimpleGraph (Fin N)) (r : Fin 4 ↪ Fin N)
   {u v : Fin N} (huv : u ≠ v) :
   fk4N G r {u, v} =
     (if G.Adj u v then 256 else 0) +
       min (∑ i : Fin 4, if G.Adj u (r i) then 2 ^ i.val else 0)
           (∑ i : Fin 4, if G.Adj v (r i) then 2 ^ i.val else 0) * 16 +
       max (∑ i : Fin 4, if G.Adj u (r i) then 2 ^ i.val else 0)
           (∑ i : Fin 4, if G.Adj v (r i) then 2 ^ i.val else 0) := by
 unfold fk4N
 have hedge : (∑ a ∈ ({u, v} : Finset (Fin N)), ∑ b ∈ ({u, v} : Finset (Fin N)),
     if G.Adj a b then 1 else 0) / 2 = if G.Adj u v then 1 else 0 := by
   rw [sum_pair huv, sum_pair huv, sum_pair huv]
   by_cases hadj : G.Adj u v
   · simp [hadj, (G.adj_comm _ _).1 hadj, SimpleGraph.irrefl]
   · have hvu : ¬ G.Adj v u := fun h => hadj ((G.adj_comm _ _).1 h)
     simp [hadj, hvu, SimpleGraph.irrefl]
 have hval : ({u, v} : Finset (Fin N)).val = u ::ₘ {v} := by
   rw [Finset.insert_val_of_notMem (by simp [huv]), Finset.singleton_val]
 rw [hedge, hval, Multiset.map_cons, Multiset.map_singleton]
 have hsp := multiset_sort_pair
   (∑ i : Fin 4, if G.Adj u (r i) then 2 ^ i.val else 0)
   (∑ i : Fin 4, if G.Adj v (r i) then 2 ^ i.val else 0)
 rw [Multiset.insert_eq_cons] at hsp
 rw [hsp]
 simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, pack16]
 split_ifs <;> ring
private lemma fk4N_aut {N : ℕ} (G : SimpleGraph (Fin N)) (r : Fin 4 ↪ Fin N)
   (τ : Equiv.Perm (Fin 4)) {A : Finset (Fin N)} (hA : A.card = 2) :
   fk4N G (τ.toEmbedding.trans r) A = actKey4 τ (fk4N G r A) := by
 rcases Finset.card_eq_two.1 hA with ⟨u, v, huv, rfl⟩
 rw [fk4N_pair_eq G (τ.toEmbedding.trans r) huv, fk4N_pair_eq G r huv]
 let m0 := ∑ i : Fin 4, if G.Adj u (r i) then 2 ^ i.val else 0
 let m1 := ∑ i : Fin 4, if G.Adj v (r i) then 2 ^ i.val else 0
 have hm0 : m0 < 16 := by
   have : m0 ≤ ∑ i : Fin 4, 2 ^ i.val := sum_le_sum fun i _ => by split_ifs <;> simp
   have h15 : (∑ i : Fin 4, 2 ^ i.val) = 15 := by decide
   omega
 have hm1 : m1 < 16 := by
   have : m1 ≤ ∑ i : Fin 4, 2 ^ i.val := sum_le_sum fun i _ => by split_ifs <;> simp
   have h15 : (∑ i : Fin 4, 2 ^ i.val) = 15 := by decide
   omega
 have hpm : ∀ w : Fin N,
     (∑ i : Fin 4, if G.Adj w (r (τ i)) then 2 ^ i.val else 0) =
       permMask4 τ (∑ i : Fin 4, if G.Adj w (r i) then 2 ^ i.val else 0) := by
   intro w; unfold permMask4
   refine sum_congr rfl fun i _ => ?_
   have hbit := sum_pow2_bit (fun j : Fin 4 => decide (G.Adj w (r j))) (τ i)
   have hsum_eq : (∑ j : Fin 4, if G.Adj w (r j) then 2 ^ j.val else 0) =
       ∑ j : Fin 4, if decide (G.Adj w (r j)) = true then 2 ^ j.val else 0 :=
     sum_congr rfl fun j _ => by simp
   rw [hsum_eq, hbit]
   by_cases h : G.Adj w (r (τ i)) <;> simp [h]
 simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, hpm]
 unfold actKey4
 change (if G.Adj u v then 256 else 0) + min (permMask4 τ m0) (permMask4 τ m1) * 16 +
     max (permMask4 τ m0) (permMask4 τ m1) =
   ((if G.Adj u v then 256 else 0) + min m0 m1 * 16 + max m0 m1) / 256 * 256 +
     min (permMask4 τ (((if G.Adj u v then 256 else 0) + min m0 m1 * 16 + max m0 m1) / 16 % 16))
         (permMask4 τ (((if G.Adj u v then 256 else 0) + min m0 m1 * 16 + max m0 m1) % 16)) * 16 +
     max (permMask4 τ (((if G.Adj u v then 256 else 0) + min m0 m1 * 16 + max m0 m1) / 16 % 16))
         (permMask4 τ (((if G.Adj u v then 256 else 0) + min m0 m1 * 16 + max m0 m1) % 16))
 have hlo : min m0 m1 < 16 := by omega
 have hhi : max m0 m1 < 16 := by omega
 have hdiv256 : ((if G.Adj u v then 256 else 0) + min m0 m1 * 16 + max m0 m1) / 256 * 256 =
     if G.Adj u v then 256 else 0 := by split_ifs <;> omega
 have hdiv16 : ((if G.Adj u v then 256 else 0) + min m0 m1 * 16 + max m0 m1) / 16 % 16 = min m0 m1 := by
   split_ifs <;> omega
 have hmod16 : ((if G.Adj u v then 256 else 0) + min m0 m1 * 16 + max m0 m1) % 16 = max m0 m1 := by
   split_ifs <;> omega
 rw [hdiv256, hdiv16, hmod16]
 by_cases hle : m0 ≤ m1
 · simp [min_eq_left hle, max_eq_right hle]
 · have hle' : m1 ≤ m0 := le_of_not_ge hle
   simp [min_eq_right hle', max_eq_left hle', min_comm, max_comm]
private def degInList (g : Nat) (S : List Nat) (v : Nat) : Nat :=
 (S.map fun u => if adj8 g v u then 1 else 0).sum
private def vCodeInList (g : Nat) (S : List Nat) (v : Nat) : Nat :=
 32 * degInList g S v + (S.map fun u => if adj8 g v u then degInList g S u else 0).sum
private def insNat (x : Nat) : List Nat → List Nat
 | [] => [x]
 | y :: ys => if x ≤ y then x :: y :: ys else y :: insNat x ys
private def insSort : List Nat → List Nat
 | [] => []
 | x :: xs => insNat x (insSort xs)
private lemma insNat_perm (x : Nat) : ∀ L : List Nat, (insNat x L).Perm (x :: L)
 | [] => List.Perm.refl _
 | y :: ys => by
   unfold insNat; split_ifs
   · exact List.Perm.refl _
   · exact ((insNat_perm x ys).cons y).trans (List.Perm.swap x y ys)
private lemma insNat_pairwise (x : Nat) : ∀ L : List Nat, L.Pairwise (· ≤ ·) → (insNat x L).Pairwise (· ≤ ·)
 | [], _ => List.pairwise_singleton _ _
 | y :: ys, h => by
   unfold insNat; split_ifs with hxy
   · rw [List.pairwise_cons] at h ⊢
     refine ⟨fun z hz => ?_, List.pairwise_cons.2 h⟩
     rcases List.mem_cons.1 hz with rfl | hz'
     · exact hxy
     · exact le_trans hxy (h.1 z hz')
   · rw [List.pairwise_cons] at h ⊢
     refine ⟨fun z hz => ?_, insNat_pairwise x ys h.2⟩
     have hz' : z ∈ x :: ys := (insNat_perm x ys).subset hz
     rcases List.mem_cons.1 hz' with rfl | hz''
     · omega
     · exact h.1 z hz''
private lemma insSort_eq_mergeSort (L : List Nat) : insSort L = L.mergeSort (· ≤ ·) := by
 have hp : (insSort L).Perm L := by
   induction L with
   | nil => exact List.Perm.refl _
   | cons x xs ih => exact (insNat_perm x (insSort xs)).trans (ih.cons x)
 have hpw : (insSort L).Pairwise (· ≤ ·) := by
   clear hp
   induction L with
   | nil => exact List.Pairwise.nil
   | cons x xs ih => exact insNat_pairwise x (insSort xs) ih
 exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
   hpw (List.pairwise_mergeSort' _ _) (hp.trans (List.mergeSort_perm _ _).symm)
private def fpSubC (g : Nat) (S : List Nat) : Nat :=
 packList256 (insSort (S.map (vCodeInList g S))).reverse
private lemma sum_fin_eq_list_map {s : ℕ} (f : Fin s → ℕ) :
   (∑ i : Fin s, f i) = ((List.finRange s).map f).sum := by
 have h1 : (Finset.univ : Finset (Fin s)).val = ↑(List.finRange s) := by
   ext x; simp [List.count_finRange]
 simp only [Finset.sum, h1, Multiset.map_coe, Multiset.sum_coe]
private lemma fpSubC_eq_fpGraph {s g : ℕ} (hsym : isSymLoopless 8 g = true)
   (enumS : Fin s ↪ Fin 8) :
   fpSubC g ((List.finRange s).map fun i => (enumS i).val) =
     fpGraph ((graphOfNat 8 g).comap enumS) := by
 let S : List Nat := (List.finRange s).map fun i => (enumS i).val
 have hdeg : ∀ i : Fin s, degInList g S (enumS i).val =
     ∑ j : Fin s, if ((graphOfNat 8 g).comap enumS).Adj i j then 1 else 0 := by
   intro i; unfold degInList
   rw [sum_fin_eq_list_map]
   simp only [S, List.map_map]
   congr 1; refine List.map_congr_left fun j _ => ?_
   simp only [Function.comp_apply, comap_adj, graphOfNat_adj_iff hsym]
 have hvc : ∀ i : Fin s, vCodeInList g S (enumS i).val =
     vCode ((graphOfNat 8 g).comap enumS) i := by
   intro i; unfold vCodeInList vCode
   rw [hdeg i]; congr 1
   rw [sum_fin_eq_list_map]
   have hmapS : (S.map fun u => if adj8 g (enumS i).val u then degInList g S u else 0) =
       (List.finRange s).map fun j => if adj8 g (enumS i).val (enumS j).val then degInList g S (enumS j).val else 0 := by
     simp only [S, List.map_map]; rfl
   rw [hmapS]
   congr 1; refine List.map_congr_left fun j _ => ?_
   simp only [hdeg j, comap_adj, graphOfNat_adj_iff hsym]
 unfold fpSubC fpGraph
 rw [insSort_eq_mergeSort]
 have huniv : (Finset.univ : Finset (Fin s)).val = ↑(List.finRange s) := by
   ext x; simp [List.count_finRange]
 rw [huniv, Multiset.map_coe, Multiset.coe_sort]
 congr 3
 have hmapS2 : S.map (vCodeInList g S) = (List.finRange s).map fun i => vCodeInList g S (enumS i).val := by
   simp only [S, List.map_map]; rfl
 rw [hmapS2]
 exact List.map_congr_left fun i _ => hvc i
private def bit8 (g i j : Nat) : Nat := Nat.land (Nat.shiftRight g (Nat.add (Nat.mul 8 i) j)) 1
private lemma bit8_eq (g i j : Nat) : bit8 g i j = cond (adj8 g i j) 1 0 := by
 unfold adj8 bit8
 have h : Nat.land (Nat.shiftRight g (Nat.add (Nat.mul 8 i) j)) 1 ≤ 1 := Nat.and_le_right
 generalize Nat.land (Nat.shiftRight g (Nat.add (Nat.mul 8 i) j)) 1 = b at h ⊢
 rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with rfl | rfl <;> rfl
private def c6 (g a b c d : Nat) : Nat :=
 Nat.add (bit8 g a b) (Nat.mul 2 (Nat.add (bit8 g a c) (Nat.mul 2 (Nat.add (bit8 g a d)
   (Nat.mul 2 (Nat.add (bit8 g b c) (Nat.mul 2 (Nat.add (bit8 g b d) (Nat.mul 2 (bit8 g c d))))))))))
private def fp4T (c : Nat) : Nat := Nat.land (Nat.shiftRight 0x69696969464667674646676723454565464667672345456523454565004444444646676723454565234545652323236344444444222243432222434300222242464667672345456544444444222243432345456523232363222243430022224223454565004444442222434300222242222243430022224221212121000021214646676744444444234545652222434323454565222243432323236300222242234545652222434300444444002222422222434321212121002222420000212123454565222243432222434321212121004444440022224200222242000021212323236300222242002222420000212100222242000021210000212100000000 (Nat.mul 32 c)) 4294967295
private lemma fp4_eq {g a b c d : Nat} (hs : isSymLoopless 8 g = true) (ha : a < 8) (hb : b < 8) (hc : c < 8)
   (hd : d < 8) : fp4T (c6 g a b c d) = fpSubC g [a, b, c, d] := by
 unfold isSymLoopless at hs
 simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hs
 unfold fpSubC vCodeInList degInList c6
 simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, bit8_eq, (hs a ha).1, (hs b hb).1,
   (hs c hc).1, (hs d hd).1, (hs b hb).2 a ha, (hs c hc).2 a ha, (hs d hd).2 a ha, (hs c hc).2 b hb,
   (hs d hd).2 b hb, (hs d hd).2 c hc]
 generalize adj8 g a b = x1; generalize adj8 g a c = x2; generalize adj8 g a d = x3
 generalize adj8 g b c = x4; generalize adj8 g b d = x5; generalize adj8 g c d = x6
 revert x1 x2 x3 x4 x5 x6; decide +kernel
private lemma bit8_ite (g i j : Nat) : bit8 g i j = if adj8 g i j then 1 else 0 := by
 rw [bit8_eq]; cases adj8 g i j <;> rfl
private def sumB (g v : Nat) : List Nat → Nat
 | [] => 0
 | u :: us => Nat.add (bit8 g v u) (sumB g v us)
private lemma sumB_eq (g v : Nat) : ∀ S, sumB g v S = (S.map fun u => if adj8 g v u then 1 else 0).sum
 | [] => rfl
 | u :: us => by
   show bit8 g v u + sumB g v us = _
   rw [sumB_eq g v us, bit8_ite]; rfl
private def sumW (g v : Nat) (S : List Nat) : List Nat → Nat
 | [] => 0
 | u :: us => Nat.add (Nat.mul (bit8 g v u) (sumB g u S)) (sumW g v S us)
private lemma sumW_eq (g v : Nat) (S : List Nat) : ∀ T, sumW g v S T =
   (T.map fun u => if adj8 g v u then degInList g S u else 0).sum
 | [] => rfl
 | u :: us => by
   show bit8 g v u * sumB g u S + sumW g v S us = _
   rw [sumW_eq g v S us, bit8_ite, sumB_eq]; unfold degInList
   by_cases h : adj8 g v u = true <;> simp [h]
private def mapV (g : Nat) (S : List Nat) : List Nat → List Nat
 | [] => []
 | v :: vs => Nat.add (Nat.mul 32 (sumB g v S)) (sumW g v S S) :: mapV g S vs
private lemma mapV_eq (g : Nat) (S : List Nat) : ∀ T, mapV g S T = T.map (vCodeInList g S)
 | [] => rfl
 | v :: vs => by
   show (32 * sumB g v S + sumW g v S S) :: mapV g S vs = _
   rw [mapV_eq g S vs, sumB_eq, sumW_eq]; rfl
private def fpF (g : Nat) (S : List Nat) : Nat := packList256 (insSort (mapV g S S)).reverse
private lemma fpF_eq (g : Nat) (S : List Nat) : fpF g S = fpSubC g S := by
 unfold fpF fpSubC; rw [mapV_eq]
private def memL (x : Nat) : List Nat → Bool
 | [] => false
 | y :: ys => cond (Nat.beq y x) true (memL x ys)
private lemma memL_sound (x : Nat) : ∀ S, memL x S = true → x ∈ S
 | [], h => absurd h Bool.false_ne_true
 | y :: ys, h => by
   unfold memL at h
   cases hb : Nat.beq y x
   · rw [hb] at h; exact List.mem_cons_of_mem _ (memL_sound x ys h)
   · rw [Nat.eq_of_beq_eq_true hb]; exact List.mem_cons_self ..
private def chkJ (g σ code ri i : Nat) : Nat → Bool
 | 0 => true
 | j + 1 => evalNat (decPerm code j) fun rj =>
     cond (Nat.beq ri rj) false (cond (adj8 g ri rj) (cond (adj8 σ i j) (chkJ g σ code ri i j) false)
       (cond (adj8 σ i j) false (chkJ g σ code ri i j)))
private lemma chkJ_spec {g σ code ri i : Nat} : ∀ n, chkJ g σ code ri i n = true →
   ∀ j < n, ri ≠ decPerm code j ∧ adj8 g ri (decPerm code j) = adj8 σ i j
 | 0, _, j, hj => absurd hj (Nat.not_lt_zero j)
 | n + 1, h, j, hj => by
   unfold chkJ at h; simp only [evalNat_eq] at h
   cases hb : Nat.beq ri (decPerm code n)
   · rw [hb] at h
     cases ha : adj8 g ri (decPerm code n) <;> cases hs : adj8 σ i n <;> rw [ha, hs] at h <;>
       first
         | exact absurd h Bool.false_ne_true
         | (rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | rfl
            · exact chkJ_spec n h j hlt
            · exact ⟨Nat.ne_of_beq_eq_false hb, ha.trans hs.symm⟩)
   · rw [hb] at h; exact absurd h Bool.false_ne_true
private def chkI (g σ code : Nat) (S : List Nat) : Nat → Bool
 | 0 => true
 | i + 1 => evalNat (decPerm code i) fun ri =>
     cond (memL ri S) (cond (chkJ g σ code ri i i) (chkI g σ code S i) false) false
private lemma chkI_spec {g σ code : Nat} {S : List Nat} (hltS : ∀ x ∈ S, x < 8) : ∀ n, chkI g σ code S n = true →
   ∀ i < n, ((decPerm code i < 8 ∧ decPerm code i ∈ S) ∧ ∀ j < i, decPerm code i ≠ decPerm code j) ∧
     ∀ j < i, adj8 g (decPerm code i) (decPerm code j) = adj8 σ i j
 | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
 | n + 1, h, i, hi => by
   unfold chkI at h; simp only [evalNat_eq] at h
   cases hm : memL (decPerm code n) S <;> cases hc : chkJ g σ code (decPerm code n) n n <;>
     rw [hm, hc] at h <;>
     first
       | exact absurd h Bool.false_ne_true
       | (rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
          · exact chkI_spec hltS n h i hlt
          · have hmem := memL_sound _ _ hm
            exact ⟨⟨⟨hltS _ hmem, hmem⟩, fun j hj => (chkJ_spec _ hc j hj).1⟩,
              fun j hj => (chkJ_spec _ hc j hj).2⟩)
private def checkEmb (s g σ code : Nat) (S : List Nat) : Bool := chkI g σ code S s
private lemma checkEmb_sound {s g σ code : Nat} {S : List Nat}
   (hsymG : isSymLoopless 8 g = true) (hsymS : isSymLoopless s σ = true)
   (hlen : S.length = s) (hnodup : S.Nodup) (hltS : ∀ x ∈ S, x < 8)
   (hchk : checkEmb s g σ code S = true) :
   ∃ r : Fin s ↪ Fin 8,
     (∀ i : Fin s, (r i).val = decPerm code i.val) ∧
     (Finset.univ.image r) = (S.pmap (fun x hx => (⟨x, hx⟩ : Fin 8)) hltS).toFinset ∧
     (∀ i j : Fin s, (graphOfNat 8 g).Adj (r i) (r j) ↔ (graphOfNat s σ).Adj i j) := by
 replace hchk := chkI_spec hltS s hchk
 have hlt : ∀ i : Fin s, decPerm code i.val < 8 := fun i => (hchk i.val i.isLt).1.1.1
 have hinj : Function.Injective (fun i : Fin s => (⟨decPerm code i.val, hlt i⟩ : Fin 8)) := by
   intro a b hab
   have hv : decPerm code a.val = decPerm code b.val := congrArg Fin.val hab
   rcases lt_trichotomy a.val b.val with h | h | h
   · exact absurd hv.symm ((hchk b.val b.isLt).1.2 a.val h)
   · exact Fin.ext h
   · exact absurd hv ((hchk a.val a.isLt).1.2 b.val h)
 let r : Fin s ↪ Fin 8 := ⟨fun i => ⟨decPerm code i.val, hlt i⟩, hinj⟩
 refine ⟨r, fun _ => rfl, ?_, ?_⟩
 · let T : Finset (Fin 8) := (S.pmap (fun x hx => (⟨x, hx⟩ : Fin 8)) hltS).toFinset
   have hsub : Finset.univ.image r ⊆ T := by
     intro x hx
     rcases mem_image.1 hx with ⟨i, _, rfl⟩
     exact List.mem_toFinset.2 (List.mem_pmap.2 ⟨decPerm code i.val, (hchk i.val i.isLt).1.1.2, rfl⟩)
   have hnodupT : (S.pmap (fun x hx => (⟨x, hx⟩ : Fin 8)) hltS).Nodup := by
     refine List.Nodup.pmap (fun a _ b _ h => congrArg Fin.val h) hnodup
   have hcardT : T.card = s := by
     rw [List.toFinset_card_of_nodup hnodupT, List.length_pmap, hlen]
   exact eq_of_subset_of_card_le hsub
     (by rw [card_image_of_injective _ r.injective, card_univ, Fintype.card_fin, hcardT])
 · have hsymG' : ∀ a b : Nat, a < 8 → b < 8 → adj8 g a b = adj8 g b a := by
     unfold isSymLoopless at hsymG
     simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hsymG
     intro a b ha hb; exact (hsymG a ha).2 b hb
   have hsymS' : ∀ a b : Nat, a < s → b < s → adj8 σ a b = adj8 σ b a := by
     unfold isSymLoopless at hsymS
     simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hsymS
     intro a b ha hb; exact (hsymS a ha).2 b hb
   have hlooG' : ∀ a : Nat, a < 8 → adj8 g a a = false := by
     unfold isSymLoopless at hsymG
     simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true'] at hsymG
     intro a ha; exact (hsymG a ha).1
   have hlooS' : ∀ a : Nat, a < s → adj8 σ a a = false := by
     unfold isSymLoopless at hsymS
     simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true'] at hsymS
     intro a ha; exact (hsymS a ha).1
   intro i j
   rw [graphOfNat_adj_iff hsymG, graphOfNat_adj_iff hsymS]
   change adj8 g (decPerm code i.val) (decPerm code j.val) = true ↔ adj8 σ i.val j.val = true
   rcases lt_trichotomy i.val j.val with hij | hij | hij
   · rw [hsymG' _ _ (hlt i) (hlt j), (hchk j.val j.isLt).2 i.val hij, hsymS' j.val i.val j.isLt i.isLt]
   · have : i = j := Fin.ext hij; subst this
     simp [hlooG' _ (hlt i), hlooS' _ i.isLt]
   · rw [(hchk i.val i.isLt).2 j.val hij]
private def evalInt {α : Type} (z : Int) (k : Int → α) : α :=
 match z with
 | .ofNat n => evalNat n fun n => k (.ofNat n)
 | .negSucc n => evalNat n fun n => k (.negSucc n)
private lemma evalInt_eq {α : Type} (z : Int) (k : Int → α) : evalInt z k = k z := by
 cases z <;> simp [evalInt, evalNat_eq]
private def sub2Data : List (Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8) :=
 [(0,1,2,3,4,5,6,7),(0,2,1,3,4,5,6,7),(0,3,1,2,4,5,6,7),(0,4,1,2,3,5,6,7),(0,5,1,2,3,4,6,7),(0,6,1,2,3,4,5,7),(0,7,1,2,3,4,5,6),(1,2,0,3,4,5,6,7),(1,3,0,2,4,5,6,7),(1,4,0,2,3,5,6,7),(1,5,0,2,3,4,6,7),(1,6,0,2,3,4,5,7),(1,7,0,2,3,4,5,6),(2,3,0,1,4,5,6,7),(2,4,0,1,3,5,6,7),(2,5,0,1,3,4,6,7),(2,6,0,1,3,4,5,7),(2,7,0,1,3,4,5,6),(3,4,0,1,2,5,6,7),(3,5,0,1,2,4,6,7),(3,6,0,1,2,4,5,7),(3,7,0,1,2,4,5,6),(4,5,0,1,2,3,6,7),(4,6,0,1,2,3,5,7),(4,7,0,1,2,3,5,6),(5,6,0,1,2,3,4,7),(5,7,0,1,2,3,4,6),(6,7,0,1,2,3,4,5)]
private def sub4Data : List (Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8) :=
 [(0,1,2,3,4,5,6,7),(0,1,2,4,3,5,6,7),(0,1,2,5,3,4,6,7),(0,1,2,6,3,4,5,7),(0,1,2,7,3,4,5,6),(0,1,3,4,2,5,6,7),(0,1,3,5,2,4,6,7),(0,1,3,6,2,4,5,7),(0,1,3,7,2,4,5,6),(0,1,4,5,2,3,6,7),(0,1,4,6,2,3,5,7),(0,1,4,7,2,3,5,6),(0,1,5,6,2,3,4,7),(0,1,5,7,2,3,4,6),(0,1,6,7,2,3,4,5),(0,2,3,4,1,5,6,7),(0,2,3,5,1,4,6,7),(0,2,3,6,1,4,5,7),(0,2,3,7,1,4,5,6),(0,2,4,5,1,3,6,7),(0,2,4,6,1,3,5,7),(0,2,4,7,1,3,5,6),(0,2,5,6,1,3,4,7),(0,2,5,7,1,3,4,6),(0,2,6,7,1,3,4,5),(0,3,4,5,1,2,6,7),(0,3,4,6,1,2,5,7),(0,3,4,7,1,2,5,6),(0,3,5,6,1,2,4,7),(0,3,5,7,1,2,4,6),(0,3,6,7,1,2,4,5),(0,4,5,6,1,2,3,7),(0,4,5,7,1,2,3,6),(0,4,6,7,1,2,3,5),(0,5,6,7,1,2,3,4),(1,2,3,4,0,5,6,7),(1,2,3,5,0,4,6,7),(1,2,3,6,0,4,5,7),(1,2,3,7,0,4,5,6),(1,2,4,5,0,3,6,7),(1,2,4,6,0,3,5,7),(1,2,4,7,0,3,5,6),(1,2,5,6,0,3,4,7),(1,2,5,7,0,3,4,6),(1,2,6,7,0,3,4,5),(1,3,4,5,0,2,6,7),(1,3,4,6,0,2,5,7),(1,3,4,7,0,2,5,6),(1,3,5,6,0,2,4,7),(1,3,5,7,0,2,4,6),(1,3,6,7,0,2,4,5),(1,4,5,6,0,2,3,7),(1,4,5,7,0,2,3,6),(1,4,6,7,0,2,3,5),(1,5,6,7,0,2,3,4),(2,3,4,5,0,1,6,7),(2,3,4,6,0,1,5,7),(2,3,4,7,0,1,5,6),(2,3,5,6,0,1,4,7),(2,3,5,7,0,1,4,6),(2,3,6,7,0,1,4,5),(2,4,5,6,0,1,3,7),(2,4,5,7,0,1,3,6),(2,4,6,7,0,1,3,5),(2,5,6,7,0,1,3,4),(3,4,5,6,0,1,2,7),(3,4,5,7,0,1,2,6),(3,4,6,7,0,1,2,5),(3,5,6,7,0,1,2,4),(4,5,6,7,0,1,2,3)]
private def sub6Data : List (Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8) :=
 [(0,1,2,3,4,5,6,7),(0,1,2,3,4,6,5,7),(0,1,2,3,4,7,5,6),(0,1,2,3,5,6,4,7),(0,1,2,3,5,7,4,6),(0,1,2,3,6,7,4,5),(0,1,2,4,5,6,3,7),(0,1,2,4,5,7,3,6),(0,1,2,4,6,7,3,5),(0,1,2,5,6,7,3,4),(0,1,3,4,5,6,2,7),(0,1,3,4,5,7,2,6),(0,1,3,4,6,7,2,5),(0,1,3,5,6,7,2,4),(0,1,4,5,6,7,2,3),(0,2,3,4,5,6,1,7),(0,2,3,4,5,7,1,6),(0,2,3,4,6,7,1,5),(0,2,3,5,6,7,1,4),(0,2,4,5,6,7,1,3),(0,3,4,5,6,7,1,2),(1,2,3,4,5,6,0,7),(1,2,3,4,5,7,0,6),(1,2,3,4,6,7,0,5),(1,2,3,5,6,7,0,4),(1,2,4,5,6,7,0,3),(1,3,4,5,6,7,0,2),(2,3,4,5,6,7,0,1)]
private def pair4Data : List (Fin 4 × Fin 4) :=
 [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
private def triple6Data : List (Fin 6 × Fin 6 × Fin 6) :=
 [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,2,3),(0,2,4),(0,2,5),(0,3,4),(0,3,5),(0,4,5),(1,2,3),(1,2,4),(1,2,5),(1,3,4),(1,3,5),(1,4,5),(2,3,4),(2,3,5),(2,4,5),(3,4,5)]
private def inter3TabW (w : Nat) : Nat := evalNat w fun w => (cond (Nat.ble 1 w) 0xeaa95a9554ba96996951ae66666645ab59a59a15a5ea9954a599ba66519996ada5856969a7a52596669ae459665a6ab1565a 0xa5954ea9a599651ba69996585ada6969525a7a96664599ae665a1566ab5a54a65a65ea51999999ba45696696ae1556a56aab)
private def inter3Tab (i : Nat) : Nat := evalNat i fun i => Nat.mod (Nat.shiftRight (inter3TabW (Nat.div i 200)) (Nat.mul 2 (Nat.mod i 200))) 4
private lemma sub2Data_ok :
   (sub2Data.map fun t => ({t.1, t.2.1} : Finset (Fin 8))).Nodup ∧
   (sub2Data.map fun t => ({t.1, t.2.1} : Finset (Fin 8))).toFinset = (univ : Finset (Fin 8)).powersetCard 2 ∧
   sub2Data.all (fun t =>
     ({t.1, t.2.1} : Finset (Fin 8))ᶜ == {t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2} &&
     ([t.1.val, t.2.1.val, t.2.2.1.val, t.2.2.2.1.val, t.2.2.2.2.1.val, t.2.2.2.2.2.1.val, t.2.2.2.2.2.2.1.val, t.2.2.2.2.2.2.2.val] : List Nat).Nodup) = true := by
 decide +kernel
private lemma sub4Data_ok :
   (sub4Data.map fun t => ({t.1, t.2.1, t.2.2.1, t.2.2.2.1} : Finset (Fin 8))).Nodup ∧
   (sub4Data.map fun t => ({t.1, t.2.1, t.2.2.1, t.2.2.2.1} : Finset (Fin 8))).toFinset = (univ : Finset (Fin 8)).powersetCard 4 ∧
   sub4Data.all (fun t =>
     ({t.1, t.2.1, t.2.2.1, t.2.2.2.1} : Finset (Fin 8))ᶜ == {t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2} &&
     ([t.1.val, t.2.1.val, t.2.2.1.val, t.2.2.2.1.val, t.2.2.2.2.1.val, t.2.2.2.2.2.1.val, t.2.2.2.2.2.2.1.val, t.2.2.2.2.2.2.2.val] : List Nat).Nodup) = true := by
 decide +kernel
private lemma sub6Data_ok :
   (sub6Data.map fun t => ({t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1} : Finset (Fin 8))).Nodup ∧
   (sub6Data.map fun t => ({t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1} : Finset (Fin 8))).toFinset = (univ : Finset (Fin 8)).powersetCard 6 ∧
   sub6Data.all (fun t =>
     ({t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1} : Finset (Fin 8))ᶜ == {t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2} &&
     ([t.1.val, t.2.1.val, t.2.2.1.val, t.2.2.2.1.val, t.2.2.2.2.1.val, t.2.2.2.2.2.1.val, t.2.2.2.2.2.2.1.val, t.2.2.2.2.2.2.2.val] : List Nat).Nodup) = true := by
 decide +kernel
private lemma pair4Data_ok :
   (pair4Data.map fun p => ({p.1, p.2} : Finset (Fin 4))).Nodup ∧
   (pair4Data.map fun p => ({p.1, p.2} : Finset (Fin 4))).toFinset = (univ : Finset (Fin 4)).powersetCard 2 ∧
   pair4Data.all (fun p => p.1 != p.2) = true := by
 decide +kernel
private lemma triple6Data_ok :
   (triple6Data.map fun p => ({p.1, p.2.1, p.2.2} : Finset (Fin 6))).Nodup ∧
   (triple6Data.map fun p => ({p.1, p.2.1, p.2.2} : Finset (Fin 6))).toFinset = (univ : Finset (Fin 6)).powersetCard 3 ∧
   triple6Data.all (fun p => p.1 != p.2.1 && p.1 != p.2.2 && p.2.1 != p.2.2) = true := by
 decide +kernel
private def inter3Nat (a0 a1 a2 b0 b1 b2 : Nat) : Nat :=
 (if a0 == b0 || a0 == b1 || a0 == b2 then 1 else 0) +
 (if a1 == b0 || a1 == b1 || a1 == b2 then 1 else 0) +
 (if a2 == b0 || a2 == b1 || a2 == b2 then 1 else 0)
private lemma inter3Nat_eq_card {a0 a1 a2 b0 b1 b2 : Fin 6}
   (ha01 : a0 ≠ a1) (ha02 : a0 ≠ a2) (ha12 : a1 ≠ a2) :
   inter3Nat a0.val a1.val a2.val b0.val b1.val b2.val =
     (({a0, a1, a2} : Finset (Fin 6)) ∩ {b0, b1, b2}).card := by
 have h1 : (({a0, a1, a2} : Finset (Fin 6)) ∩ {b0, b1, b2}).card =
     ∑ x ∈ ({a0, a1, a2} : Finset (Fin 6)), if x ∈ ({b0, b1, b2} : Finset (Fin 6)) then 1 else 0 := by
   rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter]
 rw [h1, sum_insert (by simp [ha01, ha02]), sum_insert (by simp [ha12]), sum_singleton]
 unfold inter3Nat
 simp only [mem_insert, mem_singleton, Fin.ext_iff, Bool.or_eq_true, beq_iff_eq, add_assoc, or_assoc]
private def m4T (k : Nat) : Nat := Nat.land (Nat.shiftRight 0xf0e8d8b878e4d4b474ccac6c9c5c3ce2d2b272caaa6a9a5a3ac6a6669656368e4e2e1ee1d1b171c9a969995939c5a5659555358d4d2d1dc3a3639353338b4b2b1b874727170f (Nat.mul 8 k)) 255
private def inter4Tab (i : Nat) : Nat := Nat.land (Nat.shiftRight 0x11fefb5fb5d6cfb5d6cd6cb23fb5d6cd6cb23d6cb23b238dafb5d6cd6cb23d6cb23b238dad6cb23b238dab238da8da691fb5d6cd6cb23d6cb23b238dad6cb23b238dab238da8da691d6cb23b238dab238da8da691b238da8da6918da691691448 (Nat.mul 3 (Nat.land (m4T (Nat.div i 70)) (m4T (Nat.mod i 70))))) 7
private lemma inter3Tab_ok_nat :
   (List.range 20).all (fun i => (List.range 20).all fun j =>
     let a := triple6Data[i]!; let b := triple6Data[j]!
     inter3Tab (20 * i + j) == inter3Nat a.1.val a.2.1.val a.2.2.val b.1.val b.2.1.val b.2.2.val) = true := by
 decide +kernel
private def inter4Nat (a0 a1 a2 a3 b0 b1 b2 b3 : Nat) : Nat :=
 (if a0 == b0 || a0 == b1 || a0 == b2 || a0 == b3 then 1 else 0) +
 (if a1 == b0 || a1 == b1 || a1 == b2 || a1 == b3 then 1 else 0) +
 (if a2 == b0 || a2 == b1 || a2 == b2 || a2 == b3 then 1 else 0) +
 (if a3 == b0 || a3 == b1 || a3 == b2 || a3 == b3 then 1 else 0)
private lemma inter4Nat_eq_card {a0 a1 a2 a3 b0 b1 b2 b3 : Fin 8}
   (hnd : ([a0.val, a1.val, a2.val, a3.val] : List Nat).Nodup) :
   inter4Nat a0.val a1.val a2.val a3.val b0.val b1.val b2.val b3.val =
     (({a0, a1, a2, a3} : Finset (Fin 8)) ∩ {b0, b1, b2, b3}).card := by
 simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd
 have ha01 : a0 ≠ a1 := fun h => hnd.1.1 (congrArg Fin.val h)
 have ha02 : a0 ≠ a2 := fun h => hnd.1.2.1 (congrArg Fin.val h)
 have ha03 : a0 ≠ a3 := fun h => hnd.1.2.2 (congrArg Fin.val h)
 have ha12 : a1 ≠ a2 := fun h => hnd.2.1.1 (congrArg Fin.val h)
 have ha13 : a1 ≠ a3 := fun h => hnd.2.1.2 (congrArg Fin.val h)
 have ha23 : a2 ≠ a3 := fun h => hnd.2.2.1 (congrArg Fin.val h)
 have h1 : (({a0, a1, a2, a3} : Finset (Fin 8)) ∩ {b0, b1, b2, b3}).card =
     ∑ x ∈ ({a0, a1, a2, a3} : Finset (Fin 8)), if x ∈ ({b0, b1, b2, b3} : Finset (Fin 8)) then 1 else 0 := by
   rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter]
 rw [h1, sum_insert (by simp [ha01, ha02, ha03]), sum_insert (by simp [ha12, ha13]),
   sum_insert (by simp [ha23]), sum_singleton]
 unfold inter4Nat
 simp only [mem_insert, mem_singleton, Fin.ext_iff, Bool.or_eq_true, beq_iff_eq, add_assoc, or_assoc]
private lemma inter4Tab_ok_nat :
   (List.range 70).all (fun i => (List.range 70).all fun j =>
     let a := sub4Data[i]!; let b := sub4Data[j]!
     inter4Tab (70 * i + j) == inter4Nat a.1.val a.2.1.val a.2.2.1.val a.2.2.2.1.val b.1.val b.2.1.val b.2.2.1.val b.2.2.2.1.val) = true := by
 decide +kernel
private def pairOrd (a b : ℕ) : ℕ × ℕ := if a ≤ b then (a, b) else (b, a)
private def pairLex (p : ℕ × ℕ) : ℕ := p.1 * 1024 + p.2
private lemma q_orbit_eq_gen {s nf : ℕ} (σ : SimpleGraph (Fin s))
   (qRaw : ℕ → ℕ → ℤ) (hq_sym : ∀ a b, qRaw a b = qRaw b a)
   (act : Equiv.Perm (Fin s) → ℕ → ℕ)
   (h_act_mul : ∀ τ ρ : Equiv.Perm (Fin s), isAut σ τ → isAut σ ρ → ∀ a < nf,
     act τ (act ρ a) = act (ρ * τ) a)
   (h_act_lt : ∀ τ : Equiv.Perm (Fin s), isAut σ τ → ∀ a < nf, act τ a < nf)
   (om : ℕ → ℕ → ℕ) (h_om_sym : ∀ a b, om a b = om b a)
   (h_om_aut : ∀ τ : Equiv.Perm (Fin s), isAut σ τ → ∀ a < nf, ∀ b < nf,
     om (act τ a) (act τ b) = om a b)
   (ov : ℕ → ℤ)
   (h_ov_min : ∀ a < nf, ∀ b < nf, a ≤ b →
     (∀ τ : Equiv.Perm (Fin s), isAut σ τ →
       pairLex (a, b) ≤ pairLex (pairOrd (act τ a) (act τ b))) →
     ov (om a b) = ∑ τ ∈ (univ : Finset (Equiv.Perm (Fin s))).filter (isAut σ),
       qRaw (act τ a) (act τ b)) :
   ∀ a < nf, ∀ b < nf,
     ov (om a b) = ∑ τ ∈ (univ : Finset (Equiv.Perm (Fin s))).filter (isAut σ),
       qRaw (act τ a) (act τ b) := by
 intro a ha b hb
 let Aut : Finset (Equiv.Perm (Fin s)) := (univ : Finset (Equiv.Perm (Fin s))).filter (isAut σ)
 have h1 : (1 : Equiv.Perm (Fin s)) ∈ Aut := mem_filter.2 ⟨mem_univ _, fun _ _ => Iff.rfl⟩
 let score : Equiv.Perm (Fin s) → ℕ := fun ρ => pairLex (pairOrd (act ρ a) (act ρ b))
 obtain ⟨ρ0, hρ0_mem, hρ0_min⟩ := Aut.exists_min_image score ⟨1, h1⟩
 have hρ0 : isAut σ ρ0 := (mem_filter.1 hρ0_mem).2
 set p := pairOrd (act ρ0 a) (act ρ0 b)
 have hp1 : p.1 < nf := by
   dsimp only [p]; unfold pairOrd; split_ifs <;> exact h_act_lt ρ0 hρ0 _ (by assumption)
 have hp2 : p.2 < nf := by
   dsimp only [p]; unfold pairOrd; split_ifs <;> exact h_act_lt ρ0 hρ0 _ (by assumption)
 have hp_le : p.1 ≤ p.2 := by
   dsimp only [p]; unfold pairOrd; split_ifs <;> omega
 have hp_om : om a b = om p.1 p.2 := by
   rw [← h_om_aut ρ0 hρ0 a ha b hb]
   dsimp only [p]; unfold pairOrd; split_ifs
   · rfl
   · exact h_om_sym _ _
 have hp_min : ∀ τ : Equiv.Perm (Fin s), isAut σ τ →
     pairLex (p.1, p.2) ≤ pairLex (pairOrd (act τ p.1) (act τ p.2)) := by
   intro τ hτ
   have hρτ : ρ0 * τ ∈ Aut := mem_filter.2 ⟨mem_univ _, isAut_mul hρ0 hτ⟩
   have hmin := hρ0_min (ρ0 * τ) hρτ
   have hact_eq : pairOrd (act τ p.1) (act τ p.2) = pairOrd (act (ρ0 * τ) a) (act (ρ0 * τ) b) := by
     have ha' := h_act_mul τ ρ0 hτ hρ0 a ha
     have hb' := h_act_mul τ ρ0 hτ hρ0 b hb
     have hcomm : ∀ x y : ℕ, pairOrd x y = pairOrd y x := fun x y => by
       unfold pairOrd; split_ifs <;> first | rfl | exact Prod.ext (by omega) (by omega)
     dsimp only [p]
     by_cases hle : act ρ0 a ≤ act ρ0 b
     · simp only [pairOrd, hle, ↓reduceIte, ha', hb']
     · simp only [pairOrd, hle, ↓reduceIte, ha', hb']
       exact hcomm _ _
   rw [hact_eq]; exact hmin
 rw [hp_om, h_ov_min p.1 hp1 p.2 hp2 hp_le hp_min]
 have hsum_eq : (∑ τ ∈ Aut, qRaw (act τ (act ρ0 a)) (act τ (act ρ0 b))) =
     ∑ τ ∈ Aut, qRaw (act τ a) (act τ b) := by
   refine Finset.sum_nbij' (fun τ => ρ0 * τ) (fun τ => ρ0⁻¹ * τ) ?_ ?_ ?_ ?_ ?_
   · intro τ hτ; exact mem_filter.2 ⟨mem_univ _, isAut_mul hρ0 (mem_filter.1 hτ).2⟩
   · intro τ hτ; exact mem_filter.2 ⟨mem_univ _, isAut_mul (isAut_inv hρ0) (mem_filter.1 hτ).2⟩
   · intro τ _; simp
   · intro τ _; simp
   · intro τ hτ; rw [h_act_mul τ ρ0 (mem_filter.1 hτ).2 hρ0 a ha, h_act_mul τ ρ0 (mem_filter.1 hτ).2 hρ0 b hb]
 have hcase : (p.1 = act ρ0 a ∧ p.2 = act ρ0 b) ∨ (p.1 = act ρ0 b ∧ p.2 = act ρ0 a) := by
   dsimp only [p]; unfold pairOrd; split_ifs <;> simp
 rcases hcase with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
 · rw [h1', h2']; exact hsum_eq
 · rw [h1', h2']
   have hsw : (∑ τ ∈ Aut, qRaw (act τ (act ρ0 b)) (act τ (act ρ0 a))) =
       ∑ τ ∈ Aut, qRaw (act τ (act ρ0 a)) (act τ (act ρ0 b)) :=
     sum_congr rfl fun τ _ => hq_sym _ _
   rw [hsw]; exact hsum_eq
private lemma sum_powersetCard_eq_list {α β : Type*} [DecidableEq β]
   (L : List α) (f : α → Finset β) (T : Finset (Finset β)) (g : Finset β → ℤ)
   (hnodup : (L.map f).Nodup) (hto : (L.map f).toFinset = T) :
   (∑ S ∈ T, g S) = (L.map fun x => g (f x)).sum := by
 rw [← hto, List.sum_toFinset _ hnodup, List.map_map]; rfl
private lemma sum_powersetCard_image {m d : ℕ} (rem : Fin m ↪ Fin 8) (S : Finset (Fin 8))
   (himg : Finset.univ.image rem = Sᶜ) (F : Finset (Fin 8) → Finset (Fin 8) → ℤ) :
   (∑ p ∈ Sᶜ.powersetCard d ×ˢ Sᶜ.powersetCard d, F p.1 p.2) =
     ∑ p ∈ (univ : Finset (Fin m)).powersetCard d ×ˢ (univ : Finset (Fin m)).powersetCard d,
       F (p.1.image rem) (p.2.image rem) := by
 have hbij1 : ∀ A ∈ Sᶜ.powersetCard d,
     ∃ A0 ∈ (univ : Finset (Fin m)).powersetCard d, A0.image rem = A := by
   intro A hA
   rcases mem_powersetCard.1 hA with ⟨hsub, hcard⟩
   let A0 : Finset (Fin m) := univ.filter fun i => rem i ∈ A
   have hA0 : A0.image rem = A := by
     ext y; simp only [mem_image, mem_filter, mem_univ, true_and, A0]
     constructor
     · rintro ⟨i, hi, rfl⟩; exact hi
     · intro hy; rcases mem_image.1 (himg.symm ▸ hsub hy) with ⟨i, _, rfl⟩; exact ⟨i, hy, rfl⟩
   refine ⟨A0, mem_powersetCard.2 ⟨subset_univ _, ?_⟩, hA0⟩
   rw [← card_image_of_injective A0 rem.injective, hA0, hcard]
 refine Finset.sum_nbij'
   (fun p => (univ.filter (fun i => rem i ∈ p.1), univ.filter (fun i => rem i ∈ p.2)))
   (fun p => (p.1.image rem, p.2.image rem))
   ?_ ?_ ?_ ?_ ?_
 · intro p hp
   rcases mem_product.1 hp with ⟨h1, h2⟩
   rcases hbij1 p.1 h1 with ⟨A0, hA0, hA0eq⟩
   rcases hbij1 p.2 h2 with ⟨B0, hB0, hB0eq⟩
   have h1eq : univ.filter (fun i => rem i ∈ p.1) = A0 := by
     ext i; simp only [mem_filter, mem_univ, true_and, ← hA0eq, mem_image]
     exact ⟨fun ⟨j, hj, hji⟩ => rem.injective hji ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
   have h2eq : univ.filter (fun i => rem i ∈ p.2) = B0 := by
     ext i; simp only [mem_filter, mem_univ, true_and, ← hB0eq, mem_image]
     exact ⟨fun ⟨j, hj, hji⟩ => rem.injective hji ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
   exact mem_product.2 ⟨h1eq ▸ hA0, h2eq ▸ hB0⟩
 · intro p hp
   rcases mem_product.1 hp with ⟨h1, h2⟩
   refine mem_product.2 ⟨mem_powersetCard.2 ⟨?_, ?_⟩, mem_powersetCard.2 ⟨?_, ?_⟩⟩
   · intro y hy; rw [← himg]; rcases mem_image.1 hy with ⟨i, _, rfl⟩; exact mem_image_of_mem rem (mem_univ i)
   · rw [card_image_of_injective _ rem.injective, (mem_powersetCard.1 h1).2]
   · intro y hy; rw [← himg]; rcases mem_image.1 hy with ⟨i, _, rfl⟩; exact mem_image_of_mem rem (mem_univ i)
   · rw [card_image_of_injective _ rem.injective, (mem_powersetCard.1 h2).2]
 · intro p hp
   rcases mem_product.1 hp with ⟨h1, h2⟩
   have hsub1 := (mem_powersetCard.1 h1).1; have hsub2 := (mem_powersetCard.1 h2).1
   refine Prod.ext ?_ ?_
   · ext y; simp only [mem_image, mem_filter, mem_univ, true_and]
     exact ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hy => by rcases mem_image.1 (himg.symm ▸ hsub1 hy) with ⟨i, _, rfl⟩; exact ⟨i, hy, rfl⟩⟩
   · ext y; simp only [mem_image, mem_filter, mem_univ, true_and]
     exact ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hy => by rcases mem_image.1 (himg.symm ▸ hsub2 hy) with ⟨i, _, rfl⟩; exact ⟨i, hy, rfl⟩⟩
 · intro p _
   refine Prod.ext ?_ ?_
   · ext i; simp only [mem_filter, mem_univ, true_and, mem_image]
     exact ⟨fun ⟨j, hj, hji⟩ => rem.injective hji ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
   · ext i; simp only [mem_filter, mem_univ, true_and, mem_image]
     exact ⟨fun ⟨j, hj, hji⟩ => rem.injective hji ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
 · intro p hp
   rcases mem_product.1 hp with ⟨h1, h2⟩
   have hsub1 := (mem_powersetCard.1 h1).1; have hsub2 := (mem_powersetCard.1 h2).1
   have e1 : (univ.filter fun i => rem i ∈ p.1).image rem = p.1 := by
     ext y; simp only [mem_image, mem_filter, mem_univ, true_and]
     exact ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hy => by rcases mem_image.1 (himg.symm ▸ hsub1 hy) with ⟨i, _, rfl⟩; exact ⟨i, hy, rfl⟩⟩
   have e2 : (univ.filter fun i => rem i ∈ p.2).image rem = p.2 := by
     ext y; simp only [mem_image, mem_filter, mem_univ, true_and]
     exact ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hy => by rcases mem_image.1 (himg.symm ▸ hsub2 hy) with ⟨i, _, rfl⟩; exact ⟨i, hy, rfl⟩⟩
   rw [e1, e2]
private lemma permMask4_lt (τ : Equiv.Perm (Fin 4)) (m : ℕ) : permMask4 τ m < 16 := by
 unfold permMask4
 have h1 : (∑ i : Fin 4, if (m / 2 ^ (τ i).val) % 2 = 1 then 2 ^ i.val else 0) ≤
     ∑ i : Fin 4, 2 ^ i.val := sum_le_sum fun i _ => by split_ifs <;> simp
 have h2 : (∑ i : Fin 4, 2 ^ i.val) = 15 := by decide
 omega
private lemma permMask4_one (m : ℕ) (hm : m < 16) : permMask4 1 m = m := by
 unfold permMask4; simp only [Equiv.Perm.one_apply]; interval_cases m <;> decide
private lemma permMask4_mul (τ ρ : Equiv.Perm (Fin 4)) (m : ℕ) :
   permMask4 τ (permMask4 ρ m) = permMask4 (ρ * τ) m := by
 unfold permMask4
 refine sum_congr rfl fun i _ => ?_
 have hbit := sum_pow2_bit (fun j : Fin 4 => decide ((m / 2 ^ (ρ j).val) % 2 = 1)) (τ i)
 have hsum : (∑ j : Fin 4, if (m / 2 ^ (ρ j).val) % 2 = 1 then 2 ^ j.val else 0) =
     ∑ j : Fin 4, if decide ((m / 2 ^ (ρ j).val) % 2 = 1) = true then 2 ^ j.val else 0 :=
   sum_congr rfl fun j _ => by simp
 rw [hsum, hbit]; simp only [Equiv.Perm.mul_apply]
 by_cases h : (m / 2 ^ (ρ (τ i)).val) % 2 = 1 <;> simp [h]
private def permMask4Code (c m : Nat) : Nat :=
 (if (m / 2 ^ decPerm c 0) % 2 == 1 then 1 else 0) +
 (if (m / 2 ^ decPerm c 1) % 2 == 1 then 2 else 0) +
 (if (m / 2 ^ decPerm c 2) % 2 == 1 then 4 else 0) +
 (if (m / 2 ^ decPerm c 3) % 2 == 1 then 8 else 0)
private lemma permMask4Code_eq {c : Nat} (hc : isPermPack 4 c = true) (m : Nat) :
   permMask4Code c m = permMask4 (permOfCode c) m := by
 unfold permMask4Code permMask4
 rw [Fin.sum_univ_four]
 simp only [permOfCode_val hc, beq_iff_eq]; rfl
private def bitAt (m k : Nat) : Nat := Nat.land (Nat.shiftRight m k) 1
private lemma bitif (m k b : Nat) : (if (m / 2 ^ k) % 2 == 1 then b else 0) = b * bitAt m k := by
 show _ = b * ((m >>> k) &&& 1)
 rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
 rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ k) with h | h <;> simp [h]
private def pm4 (c m : Nat) : Nat :=
 Nat.add (bitAt m (decPerm c 0)) (Nat.add (Nat.mul 2 (bitAt m (decPerm c 1)))
   (Nat.add (Nat.mul 4 (bitAt m (decPerm c 2))) (Nat.mul 8 (bitAt m (decPerm c 3)))))
private lemma pm4_eq (c m : Nat) : pm4 c m = permMask4Code c m := by
 unfold pm4 permMask4Code; simp only [bitif]
 show _ + (2 * _ + (4 * _ + 8 * _)) = _; omega
private def pm6 (c m : Nat) : Nat :=
 Nat.add (bitAt m (decPerm c 0)) (Nat.add (Nat.mul 2 (bitAt m (decPerm c 1))) (Nat.add (Nat.mul 4 (bitAt m (decPerm c 2)))
   (Nat.add (Nat.mul 8 (bitAt m (decPerm c 3))) (Nat.add (Nat.mul 16 (bitAt m (decPerm c 4))) (Nat.mul 32 (bitAt m (decPerm c 5)))))))
private def actKey4Code (c fk : Nat) : Nat :=
 let ed := fk / 256
 let a := permMask4Code c ((fk / 16) % 16)
 let b := permMask4Code c (fk % 16)
 ed * 256 + min a b * 16 + max a b
private lemma actKey4Code_eq {c : Nat} (hc : isPermPack 4 c = true) (fk : Nat) :
   actKey4Code c fk = actKey4 (permOfCode c) fk := by
 unfold actKey4Code actKey4
 rw [permMask4Code_eq hc, permMask4Code_eq hc]
private def permMask6Code (c m : Nat) : Nat :=
 (if (m / 2 ^ decPerm c 0) % 2 == 1 then 1 else 0) +
 (if (m / 2 ^ decPerm c 1) % 2 == 1 then 2 else 0) +
 (if (m / 2 ^ decPerm c 2) % 2 == 1 then 4 else 0) +
 (if (m / 2 ^ decPerm c 3) % 2 == 1 then 8 else 0) +
 (if (m / 2 ^ decPerm c 4) % 2 == 1 then 16 else 0) +
 (if (m / 2 ^ decPerm c 5) % 2 == 1 then 32 else 0)
private lemma pm6_eq (c m : Nat) : pm6 c m = permMask6Code c m := by
 unfold pm6 permMask6Code; simp only [bitif]
 show _ + (2 * _ + (4 * _ + (8 * _ + (16 * _ + 32 * _)))) = _; omega
private lemma fk6N_aut_code {g : ℕ} (r : Fin 6 ↪ Fin 8)
   {c : ℕ} (hc : isPermPack 6 c = true) (u : Fin 8) :
   fk6N (graphOfNat 8 g) ((permOfCode (s := 6) c).toEmbedding.trans r) {u} =
     permMask6Code c (fk6N (graphOfNat 8 g) r {u}) := by
 unfold fk6N permMask6Code
 simp only [sum_singleton, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
 rw [Fin.sum_univ_six]
 have hbit : ∀ j : Fin 6,
     (((∑ i : Fin 6, if (graphOfNat 8 g).Adj u (r i) then 2 ^ i.val else 0) / 2 ^ j.val) % 2 == 1) =
       decide ((graphOfNat 8 g).Adj u (r j)) := by
   intro j
   have hsum : (∑ i : Fin 6, if (graphOfNat 8 g).Adj u (r i) then 2 ^ i.val else 0) =
       ∑ i : Fin 6, if decide ((graphOfNat 8 g).Adj u (r i)) = true then 2 ^ i.val else 0 :=
     sum_congr rfl fun i _ => by simp
   rw [hsum, sum_pow2_bit]
   by_cases h : (graphOfNat 8 g).Adj u (r j) <;> simp [h]
 have hstep : ∀ k : Fin 6,
     (if (graphOfNat 8 g).Adj u (r (permOfCode (s := 6) c k)) then 2 ^ k.val else 0) =
     (if ((∑ i : Fin 6, if (graphOfNat 8 g).Adj u (r i) then 2 ^ i.val else 0) /
         2 ^ decPerm c k.val) % 2 == 1 then 2 ^ k.val else 0) := by
   intro k
   rw [← permOfCode_val hc k, hbit (permOfCode (s := 6) c k)]
   by_cases h : (graphOfNat 8 g).Adj u (r (permOfCode (s := 6) c k)) <;> simp [h]
 rw [hstep 0, hstep 1, hstep 2, hstep 3, hstep 4, hstep 5]; rfl
private def sel4 (s0 s1 s2 s3 k : Nat) : Nat :=
 cond (Nat.beq k 0) s0 (cond (Nat.beq k 1) s1 (cond (Nat.beq k 2) s2 s3))
private def cmp2 (ag bi i : Nat) : Nat :=
 Nat.land (Nat.shiftRight ag (Nat.mul 2 (Nat.land (Nat.shiftRight bi (Nat.mul 2 i)) 3))) 3
private def findEmb4 (g σ : Nat) (s0 s1 s2 s3 : Nat) : Option Nat :=
 evalNat (Nat.land (Nat.shiftRight 0xe44e8d27c93639399c6393939c1e2d27d872d84ed2d2393678786c637872784ee4e4b18de1c9e139b49cb493b4b4b18de4d8e4e4e4d2e1c9e478b49ce4d8e4e4 (Nat.mul 8 (c6 g s0 s1 s2 s3))) 255) fun ag =>
 evalNat (Nat.land (Nat.shiftRight 0xe44e7227d2879393782d3939784b6327d88dd84ec9c993879c9c6c2d9c8d9c4ee4e4b172e1d2e193b478b439b4b4b172e4d8e4e4e4c9e1d2e49cb478e4d8e4e4 (Nat.mul 8 (c6 σ 0 1 2 3))) 255) fun bi =>
 some (Nat.add (sel4 s0 s1 s2 s3 (cmp2 ag bi 0)) (Nat.mul 8 (Nat.add (sel4 s0 s1 s2 s3 (cmp2 ag bi 1))
   (Nat.mul 8 (Nat.add (sel4 s0 s1 s2 s3 (cmp2 ag bi 2)) (Nat.mul 8 (sel4 s0 s1 s2 s3 (cmp2 ag bi 3))))))))
private def d3 (c i : Nat) : Nat := Nat.land (Nat.shiftRight c (Nat.mul 3 i)) 7
private def pop6 (m : Nat) : Nat := d3 0xd6cb23b238dab238da8da691b238da8da6918da691691448 m
private def feC (A R i a code : Nat) : Nat → Bool
 | 0 => true
 | j + 1 => cond (Nat.beq (bitAt A (Nat.add (Nat.mul 6 a) (d3 code j))) (bitAt R (Nat.add (Nat.mul 8 i) j)))
     (feC A R i a code j) false
private def tryA (k : Nat → Nat) (test : Nat → Bool) : Nat → Nat
 | 0 => 0
 | a + 1 => evalNat (cond (test a) (k a) 0) fun r => cond (Nat.beq r 0) (tryA k test a) r
private def feT (A R dg dR : Nat) : Nat → Nat → Nat → Nat → Nat
 | 0, _, _, code => Nat.add code 262144
 | n + 1, i, used, code =>
   tryA (fun a => evalNat (Nat.add code (Nat.mul a (Nat.pow 8 i))) fun c =>
       evalNat (Nat.add used (Nat.pow 2 a)) fun u => evalNat (Nat.succ i) fun i' => feT A R dg dR n i' u c)
     (fun a => cond (Nat.beq (bitAt used a) 1) false
       (cond (Nat.beq (d3 dg a) (d3 dR i)) (feC A R i a code i) false)) 6
private def pk6 (b : Nat) (f : Nat → Nat) : Nat :=
 Nat.add (f 0) (Nat.mul b (Nat.add (f 1) (Nat.mul b (Nat.add (f 2) (Nat.mul b (Nat.add (f 3)
   (Nat.mul b (Nat.add (f 4) (Nat.mul b (f 5))))))))))
private def findEmb6 (g σ s0 s1 s2 s3 s4 s5 : Nat) : Option Nat :=
 evalNat (pk6 8 fun a => Nat.casesOn a s0 fun a => Nat.casesOn a s1 fun a => Nat.casesOn a s2 fun a =>
   Nat.casesOn a s3 fun a => Nat.casesOn a s4 fun _ => s5) fun sp =>
 evalNat (pk6 64 fun a => pk6 2 fun k => bit8 g (d3 sp a) (d3 sp k)) fun A =>
 evalNat (pk6 8 fun a => pop6 (Nat.land (Nat.shiftRight A (Nat.mul 6 a)) 63)) fun dg =>
 evalNat (pk6 8 fun i => pop6 (Nat.land (Nat.shiftRight σ (Nat.mul 8 i)) 63)) fun dR =>
 evalNat (feT A σ dg dR 6 0 0 0) fun r =>
 cond (Nat.beq r 0) none (some (pk6 8 fun i => d3 sp (d3 r i)))
private def XF (B : ℕ) (x : ℕ → ℕ) (n : ℕ) : ℕ := ∑ k ∈ Finset.range n, x k * B ^ k
private def YR (B : ℕ) (x : ℕ → ℕ) : ℕ → ℕ
 | 0 => 0
 | n + 1 => B * YR B x n + x n
private def GS (B : ℕ) : ℕ → ℕ
 | 0 => 0
 | n + 1 => B * GS B n + 1
private lemma GS_succ' (B : ℕ) : ∀ n, B * GS B n + 1 = GS B n + B ^ n
 | 0 => by simp [GS]
 | n + 1 => by
   have ih := GS_succ' B n
   calc B * (B * GS B n + 1) + 1 = B * (GS B n + B ^ n) + 1 := by rw [ih]
     _ = (B * GS B n + 1) + B ^ (n + 1) := by rw [pow_succ]; ring
private lemma GS_eq_YR (B : ℕ) : ∀ n, GS B n = YR B (fun _ => 1) n
 | 0 => rfl
 | n + 1 => by show B * GS B n + 1 = B * YR B (fun _ => 1) n + 1; rw [GS_eq_YR B n]
private lemma XF_le (B M : ℕ) (x : ℕ → ℕ) : ∀ n, (∀ k < n, x k ≤ M) → XF B x n ≤ M * GS B n
 | 0, _ => by simp [XF, GS]
 | n + 1, h => by
   have ih := XF_le B M x n (fun k hk => h k (Nat.lt_succ_of_lt hk))
   have hx := h n (Nat.lt_succ_self n)
   have hg : GS B (n + 1) = GS B n + B ^ n := GS_succ' B n
   unfold XF at ih ⊢
   rw [Finset.sum_range_succ, hg, mul_add]
   exact Nat.add_le_add ih (Nat.mul_le_mul_right _ hx)
private lemma XF_add (B : ℕ) (x y : ℕ → ℕ) (n : ℕ) :
   XF B x n + XF B y n = XF B (fun k => x k + y k) n := by
 unfold XF; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
private lemma YR_add (B : ℕ) (x y : ℕ → ℕ) : ∀ n, YR B x n + YR B y n = YR B (fun k => x k + y k) n
 | 0 => rfl
 | n + 1 => by
   show (B * YR B x n + x n) + (B * YR B y n + y n) = B * YR B (fun k => x k + y k) n + (x n + y n)
   rw [← YR_add B x y n]; ring
private lemma YR_shift (B : ℕ) (x : ℕ → ℕ) : ∀ n, YR B x (n + 1) = x 0 * B ^ n + YR B (fun k => x (k + 1)) n
 | 0 => by simp [YR]
 | n + 1 => by
   show B * YR B x (n + 1) + x (n + 1) = x 0 * B ^ (n + 1) + (B * YR B (fun k => x (k + 1)) n + x (n + 1))
   rw [YR_shift B x n, pow_succ]; ring
private lemma ip_inv (B M : ℕ) (x y : ℕ → ℕ) : ∀ n, (∀ k < n, x k ≤ M) → (∀ k < n, y k ≤ M) →
   ∃ L H : ℕ, B * (XF B x n * YR B y n) =
       L + (∑ k ∈ Finset.range n, x k * y k) * B ^ n + H * B ^ (n + 1) ∧ L ≤ n * (M * M) * GS B n
 | 0, _, _ => ⟨0, 0, by simp [XF, YR], by simp⟩
 | n + 1, hx, hy => by
   obtain ⟨L, H, he, hL⟩ := ip_inv B M x y n (fun k hk => hx k (Nat.lt_succ_of_lt hk))
     (fun k hk => hy k (Nat.lt_succ_of_lt hk))
   have hXn := XF_le B M x n (fun k hk => hx k (Nat.lt_succ_of_lt hk))
   have hyn := hy n (Nat.lt_succ_self n)
   refine ⟨B * (L + y n * XF B x n), H + x n * YR B y n, ?_, ?_⟩
   · have hX : XF B x (n + 1) = XF B x n + x n * B ^ n := by unfold XF; rw [Finset.sum_range_succ]
     have hY : YR B y (n + 1) = B * YR B y n + y n := rfl
     have h3 : B * ((XF B x n + x n * B ^ n) * (B * YR B y n + y n)) =
         B * (B * (XF B x n * YR B y n)) + B * (y n * XF B x n) + x n * YR B y n * B ^ (n + 2) +
           x n * y n * B ^ (n + 1) := by ring
     rw [hX, hY, Finset.sum_range_succ, h3, he]; ring
   · have h1 : y n * XF B x n ≤ M * (M * GS B n) := Nat.mul_le_mul hyn hXn
     calc B * (L + y n * XF B x n) ≤ B * (n * (M * M) * GS B n + M * (M * GS B n)) :=
             Nat.mul_le_mul_left _ (Nat.add_le_add hL h1)
       _ = (n + 1) * (M * M) * (B * GS B n) := by ring
       _ ≤ (n + 1) * (M * M) * GS B (n + 1) :=
             Nat.mul_le_mul_left _ (by show B * GS B n ≤ B * GS B n + 1; omega)
private lemma ip_eq (B M n : ℕ) (x y : ℕ → ℕ) (hx : ∀ k < n, x k ≤ M) (hy : ∀ k < n, y k ≤ M)
   (hB : n * (M * M) < B) :
   B * (XF B x n * YR B y n) / B ^ n % B = ∑ k ∈ Finset.range n, x k * y k := by
 obtain ⟨L, H, he, hL⟩ := ip_inv B M x y n hx hy
 have hLlt : L < B ^ n := by
   have h1 : L + GS B n ≤ B * GS B n := by
     calc L + GS B n ≤ n * (M * M) * GS B n + GS B n := Nat.add_le_add_right hL _
       _ = (n * (M * M) + 1) * GS B n := by ring
       _ ≤ B * GS B n := Nat.mul_le_mul_right _ hB
   have := GS_succ' B n; omega
 have hD : (∑ k ∈ Finset.range n, x k * y k) < B := by
   calc (∑ k ∈ Finset.range n, x k * y k) ≤ ∑ _k ∈ Finset.range n, M * M :=
         Finset.sum_le_sum fun k hk =>
           Nat.mul_le_mul (hx k (Finset.mem_range.1 hk)) (hy k (Finset.mem_range.1 hk))
     _ = n * (M * M) := by simp
     _ < B := hB
 rw [he, show L + (∑ k ∈ Finset.range n, x k * y k) * B ^ n + H * B ^ (n + 1) =
     L + ((∑ k ∈ Finset.range n, x k * y k) + H * B) * B ^ n by ring,
   Nat.add_mul_div_right _ _ (Nat.pos_of_ne_zero (by omega)), Nat.div_eq_of_lt hLlt, zero_add,
   Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hD]
private def ipC (B Bn X Y : ℕ) : ℕ := B * (X * Y) / Bn % B
private lemma GS_eq_XF (B : ℕ) : ∀ n, GS B n = XF B (fun _ => 1) n
 | 0 => by simp [GS, XF]
 | n + 1 => by
   have h : GS B (n + 1) = GS B n + B ^ n := GS_succ' B n
   rw [h, GS_eq_XF B n]; unfold XF; rw [Finset.sum_range_succ, one_mul]
private lemma XF_app (B : ℕ) (x : ℕ → ℕ) (k m : ℕ) :
   XF B x (k + m) = XF B x k + B ^ k * XF B (fun t => x (k + t)) m := by
 unfold XF; rw [Finset.sum_range_add, Finset.mul_sum]
 congr 1; exact Finset.sum_congr rfl fun t _ => by rw [pow_add]; ring
private lemma YR_app (B : ℕ) (y : ℕ → ℕ) (k : ℕ) : ∀ m,
   YR B y (k + m) = B ^ m * YR B y k + YR B (fun t => y (k + t)) m
 | 0 => by simp [YR]
 | m + 1 => by
   show B * YR B y (k + m) + y (k + m) =
     B ^ (m + 1) * YR B y k + (B * YR B (fun t => y (k + t)) m + y (k + m))
   rw [YR_app B y k m, pow_succ]; ring
private lemma YR_congr (B : ℕ) (x y : ℕ → ℕ) : ∀ n, (∀ k < n, x k = y k) → YR B x n = YR B y n
 | 0, _ => rfl
 | n + 1, h => by
   show B * YR B x n + x n = B * YR B y n + y n
   rw [YR_congr B x y n (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]
private lemma YR_smul (B c : ℕ) (y : ℕ → ℕ) : ∀ n, YR B (fun k => y k * c) n = YR B y n * c
 | 0 => by simp [YR]
 | n + 1 => by
   show B * YR B (fun k => y k * c) n + y n * c = (B * YR B y n + y n) * c
   rw [YR_smul B c y n]; ring
private lemma YR_sum (B m : ℕ) (y : ℕ → ℕ → ℕ) : ∀ n,
   YR B (fun k => ∑ j ∈ range m, y j k) n = ∑ j ∈ range m, YR B (y j) n
 | 0 => by simp [YR]
 | n + 1 => by
   show B * YR B (fun k => ∑ j ∈ range m, y j k) n + ∑ j ∈ range m, y j n =
     ∑ j ∈ range m, (B * YR B (y j) n + y j n)
   rw [YR_sum B m y n, sum_add_distrib, mul_sum]
private lemma YR_single (B a : ℕ) : ∀ D,
   YR B (fun b => if a = b then 1 else 0) D = if a < D then B ^ (D - 1 - a) else 0
 | 0 => by simp [YR]
 | D + 1 => by
   show B * YR B (fun b => if a = b then 1 else 0) D + (if a = D then 1 else 0) = _
   rw [YR_single B a D]
   rcases lt_trichotomy a D with h | h | h
   · have e : D + 1 - 1 - a = (D - 1 - a) + 1 := by omega
     rw [if_pos h, if_neg (ne_of_lt h), if_pos (Nat.lt_succ_of_lt h), e, pow_succ]; ring
   · subst h; simp
   · simp [not_lt.2 (le_of_lt h), ne_of_gt h, show ¬ a < D + 1 by omega]
private lemma divmod_blk {n D t : ℕ} (ht : t < D) : (n * D + t) / D = n ∧ (n * D + t) % D = t := by
 have hD : 0 < D := by omega
 constructor
 · rw [add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt ht, zero_add]
 · rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
private lemma XF_flat (B D : ℕ) (x : ℕ → ℕ → ℕ) : ∀ n,
   XF (B ^ D) (fun i => XF B (x i) D) n = XF B (fun p => x (p / D) (p % D)) (n * D)
 | 0 => by simp [XF]
 | n + 1 => by
   have h1 : XF (B ^ D) (fun i => XF B (x i) D) (n + 1) =
       XF (B ^ D) (fun i => XF B (x i) D) n + XF B (x n) D * (B ^ D) ^ n := by
     unfold XF; rw [Finset.sum_range_succ]
   rw [h1, XF_flat B D x n, show (n + 1) * D = n * D + D by ring, XF_app, ← pow_mul, mul_comm D n,
     mul_comm (XF B (x n) D)]
   congr 2
   unfold XF; refine Finset.sum_congr rfl fun t ht => ?_
   obtain ⟨e1, e2⟩ := divmod_blk (n := n) (Finset.mem_range.1 ht)
   simp only [e1, e2]
private lemma YR_flat (B D : ℕ) (y : ℕ → ℕ → ℕ) : ∀ n,
   YR (B ^ D) (fun i => YR B (y i) D) n = YR B (fun p => y (p / D) (p % D)) (n * D)
 | 0 => by simp [YR]
 | n + 1 => by
   show B ^ D * YR (B ^ D) (fun i => YR B (y i) D) n + YR B (y n) D = _
   rw [YR_flat B D y n, show (n + 1) * D = n * D + D by ring, YR_app]
   congr 1
   refine YR_congr B _ _ D fun t ht => ?_
   obtain ⟨e1, e2⟩ := divmod_blk (n := n) ht
   simp only [e1, e2]
private lemma ssm_core (B D n M Mw : ℕ) (f : ℕ → ℕ) (qn wn : ℕ → ℕ → ℕ)
   (hf : ∀ i < n, f i < D) (hq : ∀ a < D, ∀ b < D, qn a b ≤ M)
   (hw : ∀ i < n, ∀ j < n, wn i j ≤ Mw) (hM : n * Mw ≤ M) (hB : n * D * (M * M) < B) :
   B * (XF (B ^ D) (fun i => XF B (qn (f i)) D) n *
     ∑ j ∈ range n, YR (B ^ D) (fun i => wn i j) n * B ^ (D - 1 - f j)) / (B ^ D) ^ n % B =
   ∑ i ∈ range n, ∑ j ∈ range n, wn i j * qn (f i) (f j) := by
 have hD : ∀ p, p < n * D → p / D < n ∧ p % D < D := fun p hp => by
   have hDp : 0 < D := Nat.pos_of_ne_zero (by rintro rfl; simp at hp)
   exact ⟨(Nat.div_lt_iff_lt_mul hDp).2 hp, Nat.mod_lt _ hDp⟩
 have hY : (∑ j ∈ range n, YR (B ^ D) (fun i => wn i j) n * B ^ (D - 1 - f j)) =
     YR B (fun p => ∑ j ∈ range n, (if f j = p % D then 1 else 0) * wn (p / D) j) (n * D) := by
   rw [← YR_flat B D (fun i b => ∑ j ∈ range n, (if f j = b then 1 else 0) * wn i j) n]
   have h2 : ∀ i, YR B (fun b => ∑ j ∈ range n, (if f j = b then 1 else 0) * wn i j) D =
       ∑ j ∈ range n, wn i j * B ^ (D - 1 - f j) := fun i => by
     rw [YR_sum]
     refine sum_congr rfl fun j hj => ?_
     rw [YR_smul, YR_single, if_pos (hf j (mem_range.1 hj)), mul_comm]
   simp only [h2]
   rw [YR_sum]
   exact sum_congr rfl fun j _ => (YR_smul _ _ _ n).symm
 rw [hY, XF_flat, ← pow_mul, mul_comm D n,
   ip_eq B M (n * D) _ _ (fun p hp => hq _ (hf _ (hD p hp).1) _ (hD p hp).2) (fun p hp => ?_) hB]
 · have hfl := XF_flat 1 D (fun i b => qn (f i) b * ∑ j ∈ range n, (if f j = b then 1 else 0) * wn i j) n
   simp only [XF, one_pow, mul_one] at hfl
   rw [← hfl]
   refine sum_congr rfl fun i _ => ?_
   simp only [mul_sum]
   rw [sum_comm]
   refine sum_congr rfl fun j hj => ?_
   have hfj := hf j (mem_range.1 hj)
   rw [sum_eq_single (f j) (fun b _ hb => by rw [if_neg (Ne.symm hb)]; ring)
     (fun h => absurd (mem_range.2 hfj) h), if_pos rfl]; ring
 · calc (∑ j ∈ range n, (if f j = p % D then 1 else 0) * wn (p / D) j)
       ≤ ∑ _j ∈ range n, Mw := sum_le_sum fun j hj => by
         have := hw _ (hD p hp).1 j (mem_range.1 hj)
         split_ifs <;> omega
     _ = n * Mw := by simp
     _ ≤ M := hM
private def hornF (B : ℕ) (d : ℕ → ℕ) (n : ℕ) : ℕ → ℕ :=
 Nat.rec (fun acc => acc) (fun k ih acc => evalNat (Nat.add (Nat.mul acc B) (d k)) ih) n
private lemma hornF_eq (B : ℕ) (d : ℕ → ℕ) : ∀ n acc, hornF B d n acc = acc * B ^ n + XF B d n
 | 0, acc => by simp [hornF, XF]
 | n + 1, acc => by
   show evalNat (Nat.add (Nat.mul acc B) (d n)) (hornF B d n) = _
   rw [evalNat_eq, hornF_eq B d n]
   show (acc * B + d n) * B ^ n + XF B d n = _
   unfold XF; rw [Finset.sum_range_succ, pow_succ]; ring
private def ssmX (Z : ℕ) (row f : ℕ → ℕ) (n : ℕ) : ℕ → ℕ :=
 Nat.rec (fun acc => acc)
   (fun i ih acc => evalNat (f i) fun a => ih (Nat.add (Nat.mul acc Z) (row a))) n
private lemma ssmX_eq (Z : ℕ) (row f : ℕ → ℕ) : ∀ n acc,
   ssmX Z row f n acc = acc * Z ^ n + XF Z (fun i => row (f i)) n
 | 0, acc => by simp [ssmX, XF]
 | n + 1, acc => by
   show evalNat (f n) (fun a => ssmX Z row f n (Nat.add (Nat.mul acc Z) (row a))) = _
   rw [evalNat_eq, ssmX_eq Z row f n]
   show (acc * Z + row (f n)) * Z ^ n + XF Z (fun i => row (f i)) n = _
   unfold XF; rw [Finset.sum_range_succ, pow_succ]; ring
private def ssmY (B D1 : ℕ) (wm f : ℕ → ℕ) (n : ℕ) : ℕ → ℕ :=
 Nat.rec (fun acc => acc)
   (fun j ih acc => evalNat (f j) fun a =>
     ih (Nat.add acc (Nat.mul (wm j) (Nat.pow B (Nat.sub D1 a))))) n
private lemma ssmY_eq (B D1 : ℕ) (wm f : ℕ → ℕ) : ∀ n acc,
   ssmY B D1 wm f n acc = acc + ∑ j ∈ range n, wm j * B ^ (D1 - f j)
 | 0, acc => by simp [ssmY]
 | n + 1, acc => by
   show evalNat (f n) (fun a => ssmY B D1 wm f n (Nat.add acc (Nat.mul (wm n) (Nat.pow B (Nat.sub D1 a))))) = _
   rw [evalNat_eq, ssmY_eq B D1 wm f n, Finset.sum_range_succ]
   show acc + wm n * B ^ (D1 - f n) + _ = _
   ring
private def sumSymMat (n D B : ℕ) (off : ℤ) (w : ℕ → ℕ → ℤ) (f : ℕ → ℕ)
   (q : ℕ → ℕ → ℤ) : ℤ :=
 evalNat (Nat.pow B D) fun Z => evalNat (Nat.pow Z n) fun Bn =>
 Int.sub (Int.ofNat (ipC B Bn (ssmX Z (fun a => hornF B (fun b => (q a b + off).toNat) D 0) f n 0) (ssmY B (Nat.sub D 1) (fun j => YR Z (fun i => (w i j).toNat) n) f n 0)))
   (Int.mul off (Int.ofNat (ipC B Bn (GS B (Nat.mul n D)) (ssmY B (Nat.sub D 1) (fun j => YR Z (fun i => (w i j).toNat) n) f n 0))))
private lemma sumSymMat_eq (n D B M Mw : ℕ) (off : ℤ) (w : ℕ → ℕ → ℤ) (f : ℕ → ℕ) (q : ℕ → ℕ → ℤ)
   (hf : ∀ i < n, f i < D) (hq : ∀ a < D, ∀ b < D, 0 ≤ q a b + off ∧ q a b + off ≤ M)
   (hw : ∀ i < n, ∀ j < n, 0 ≤ w i j ∧ w i j ≤ Mw) (hM : n * Mw ≤ M) (hM1 : 1 ≤ M)
   (hB : n * D * (M * M) < B) :
   sumSymMat n D B off w f q = ∑ i ∈ range n, ∑ j ∈ range n, w i j * q (f i) (f j) := by
 unfold sumSymMat
 simp only [evalNat_eq, ssmX_eq, ssmY_eq, hornF_eq, zero_mul, zero_add, ipC]
 have hwn : ∀ i < n, ∀ j < n, (w i j).toNat ≤ Mw := fun i hi j hj => by
   have := hw i hi j hj; omega
 have h1 := ssm_core B D n M Mw f (fun a b => (q a b + off).toNat) (fun i j => (w i j).toNat) hf
   (fun a ha b hb => by have := hq a ha b hb; omega) hwn hM hB
 have h2 := ssm_core B D n M Mw f (fun _ _ => 1) (fun i j => (w i j).toNat) hf
   (fun _ _ _ _ => hM1) hwn hM hB
 rw [XF_flat] at h2
 have hgs : GS B (Nat.mul n D) = XF B (fun _ => 1) (n * D) := GS_eq_XF B _
 show ((B * (_ * _) / (B ^ D) ^ n % B : ℕ) : ℤ) - off * ((B * (GS B (Nat.mul n D) * _) / (B ^ D) ^ n % B : ℕ) : ℤ) = _
 rw [hgs]
 erw [h1, h2]
 push_cast
 simp only [mul_one]
 rw [mul_sum, ← sum_sub_distrib]
 refine sum_congr rfl fun i hi => ?_
 rw [mul_sum, ← sum_sub_distrib]
 refine sum_congr rfl fun j hj => ?_
 have hi' := mem_range.1 hi; have hj' := mem_range.1 hj
 have a1 := hw i hi' j hj'
 have a2 := hq _ (hf i hi') _ (hf j hj')
 rw [Int.toNat_of_nonneg a1.1, Int.toNat_of_nonneg a2.1]; ring
private def packBits (bits : Nat) : List Nat → Nat
 | [] => 0
 | x :: xs => x + 2 ^ bits * packBits bits xs
private lemma dec_packBits (bits : Nat) (l : List Nat) (hlt : ∀ x ∈ l, x < 2 ^ bits) :
   ∀ i < l.length, (packBits bits l / 2 ^ (bits * i)) % (2 ^ bits) = l[i]! := by
 induction l with
 | nil => intro i hi; simp at hi
 | cons x xs ih =>
   intro i hi
   have hpos : 0 < 2 ^ bits := by positivity
   cases i with
   | zero =>
     have hx : x < 2 ^ bits := hlt x (List.mem_cons_self ..)
     unfold packBits
     simp only [mul_zero, pow_zero, Nat.div_one, List.getElem!_cons_zero]
     rw [add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
   | succ i' =>
     have hx : x < 2 ^ bits := hlt x (List.mem_cons_self ..)
     have hxs : ∀ y ∈ xs, y < 2 ^ bits := fun y hy => hlt y (List.mem_cons_of_mem _ hy)
     have hi' : i' < xs.length := by simpa using hi
     have hpow : 2 ^ (bits * (i' + 1)) = 2 ^ bits * 2 ^ (bits * i') := by
       rw [Nat.mul_add, mul_one, pow_add, mul_comm]
     unfold packBits
     rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hx, zero_add]
     simpa using ih hxs i' hi'
private def fk0C (g a b c d : Nat) : Nat :=
 let e01 := if adj8 g a b then 1 else 0
 let e02 := if adj8 g a c then 1 else 0
 let e03 := if adj8 g a d then 1 else 0
 let e12 := if adj8 g b c then 1 else 0
 let e13 := if adj8 g b d then 1 else 0
 let e23 := if adj8 g c d then 1 else 0
 let e := e01 + e02 + e03 + e12 + e13 + e23
 let d0 := e01 + e02 + e03
 let d1 := e01 + e12 + e13
 let d2 := e02 + e12 + e23
 let d3 := e03 + e13 + e23
 e * 4 + max d0 (max d1 (max d2 d3))
private lemma fk0N_quad_eq {g : Nat} (hsym : isSymLoopless 8 g = true)
   {a b c d : Fin 8} (hnd : ([a.val, b.val, c.val, d.val] : List Nat).Nodup) :
   fk0N (graphOfNat 8 g) {a, b, c, d} = fk0C g a.val b.val c.val d.val := by
 simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd
 have hab : a ≠ b := fun h => hnd.1.1 (congrArg Fin.val h)
 have hac : a ≠ c := fun h => hnd.1.2.1 (congrArg Fin.val h)
 have had : a ≠ d := fun h => hnd.1.2.2 (congrArg Fin.val h)
 have hbc : b ≠ c := fun h => hnd.2.1.1 (congrArg Fin.val h)
 have hbd : b ≠ d := fun h => hnd.2.1.2 (congrArg Fin.val h)
 have hcd : c ≠ d := fun h => hnd.2.2.1 (congrArg Fin.val h)
 have hG := fun x y : Fin 8 => graphOfNat_adj_iff hsym x y
 have hsymA : ∀ x y : Fin 8, adj8 g x.val y.val = adj8 g y.val x.val := fun x y => by
   have h1 := (graphOfNat 8 g).adj_comm x y
   rw [hG, hG] at h1; cases hx : adj8 g x.val y.val <;> cases hy : adj8 g y.val x.val <;> simp_all
 have hirr : ∀ x : Fin 8, ¬ (graphOfNat 8 g).Adj x x := fun x => (graphOfNat 8 g).loopless.irrefl x
 unfold fk0N fk0C
 have hdeg : ∀ u : Fin 8, (∑ v ∈ ({a, b, c, d} : Finset (Fin 8)), if (graphOfNat 8 g).Adj u v then 1 else 0) =
     (if (graphOfNat 8 g).Adj u a then 1 else 0) + (if (graphOfNat 8 g).Adj u b then 1 else 0) +
     (if (graphOfNat 8 g).Adj u c then 1 else 0) + (if (graphOfNat 8 g).Adj u d then 1 else 0) := fun u => by
   rw [sum_insert (by simp [hab, hac, had]), sum_insert (by simp [hbc, hbd]), sum_insert (by simp [hcd]), sum_singleton]; ring
 simp_rw [hdeg]
 rw [sum_insert (by simp [hab, hac, had]), sum_insert (by simp [hbc, hbd]), sum_insert (by simp [hcd]), sum_singleton]
 rw [Finset.sup_insert, Finset.sup_insert, Finset.sup_insert, Finset.sup_singleton]
 simp only [hirr, ↓reduceIte, hG, hsymA b a, hsymA c a, hsymA d a, hsymA c b, hsymA d b, hsymA d c]
 simp only [zero_add, add_zero]
 congr 1
 congr 1
 have h2 : ∀ x01 x02 x03 x12 x13 x23 : Nat,
     ((x01 + x02 + x03) + ((x01 + x12 + x13) + ((x02 + x12 + x23) + (x03 + x13 + x23)))) / 2 =
       x01 + x02 + x03 + x12 + x13 + x23 := by intro x01 x02 x03 x12 x13 x23; omega
 exact h2 _ _ _ _ _ _
private def w4Val (t : Nat) : Int :=
 match t with | 0 => 66977280 | 1 => 3939840 | 2 => 437760 | 3 => 69120 | _ => 13824
private lemma w4Val_eq : ∀ t : Fin 5, w4Val t.val = wCoeff 4 t.val := by decide
private lemma w4Val_bd (t : Nat) : 0 ≤ w4Val t ∧ w4Val t ≤ 66977280 := by
 unfold w4Val; split <;> norm_num
private def evalS0C (B : Nat) (off : Int) (fk0Tab : Nat → Nat) (q : Nat → Nat → Int) (g : Nat) : Int :=
 let fp := packBits 3 (sub4Data.map fun t => fk0Tab (fk0C g t.1.val t.2.1.val t.2.2.1.val t.2.2.2.1.val))
 evalNat fp fun fp =>
   sumSymMat 70 8 B off (fun i j => w4Val (inter4Tab (70 * i + j))) (fun i => (fp / 2 ^ (3 * i)) % 8) q
private lemma sum_range_eq_list_int (n : Nat) (f : Nat → Int) :
   (∑ i ∈ Finset.range n, f i) = ((List.range n).map f).sum := by
 induction n with
 | zero => simp
 | succ k ih => rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ih]
private lemma sos8_s0_eval_eq (nvec : Nat) (fk0Tab : Nat → Nat) (vf : Nat → Nat → Int) (q : Nat → Nat → Int)
   (hfk : ∀ fk, fk0Tab fk < 8)
   (hq : ∀ a < 8, ∀ b < 8, q a b = ∑ k : Fin nvec, vf k.val a * vf k.val b)
   (B M : Nat) (off : Int) (hqb : ∀ a < 8, ∀ b < 8, 0 ≤ q a b + off ∧ q a b + off ≤ M)
   (hM : 70 * 66977280 ≤ M) (hB : 70 * 8 * (M * M) < B)
   {g : Nat} (hsym : isSymLoopless 8 g = true) :
   (∑ k : Fin nvec, ∑ π : Equiv.Perm (Fin 8),
     F_sos8 (s := 0) (d := 4) rfl (graphOfNat 0 0)
       (fun G S => vf k.val (fk0Tab (fk0N G S))) ((graphOfNat 8 g).comap π)) =
     evalS0C B off fk0Tab q g := by
 set G := graphOfNat 8 g
 have hstep : ∀ k : Fin nvec,
     (∑ π : Equiv.Perm (Fin 8), F_sos8 (s := 0) (d := 4) rfl (graphOfNat 0 0)
       (fun G' S => vf k.val (fk0Tab (fk0N G' S))) (G.comap π)) =
     ∑ p ∈ (univ : Finset (Fin 8)).powersetCard 4 ×ˢ (univ : Finset (Fin 8)).powersetCard 4,
       wCoeff 4 (p.1 ∩ p.2).card * (vf k.val (fk0Tab (fk0N G p.1)) * vf k.val (fk0Tab (fk0N G p.2))) := by
   intro k
   have hs := symm_sos8_eq (s := 0) (d := 4) rfl G (graphOfNat 0 0)
     (fun G' S => vf k.val (fk0Tab (fk0N G' S)))
     (fun _ S => vf k.val (fk0Tab (fk0N G S)))
     (fun g' S _ => by rw [fk0N_comap])
   rw [hs]
   let r0 : Fin 0 ↪ Fin 8 := ⟨Fin.elim0, fun a => a.elim0⟩
   have hfilt : (univ : Finset (Fin 0 ↪ Fin 8)).filter
       (fun r => ∀ i j : Fin 0, G.Adj (r i) (r j) ↔ (graphOfNat 0 0).Adj i j) = {r0} := by
     ext r; simp only [mem_filter, mem_univ, true_and, mem_singleton]
     exact ⟨fun _ => by ext i; exact i.elim0, fun _ i => i.elim0⟩
   have hc : (Finset.univ.image r0)ᶜ = (univ : Finset (Fin 8)) := by
     ext x; simp only [mem_compl, mem_image, mem_univ, true_and, iff_true, not_exists]; intro i; exact i.elim0
   rw [hfilt, sum_singleton, hc]
 simp_rw [hstep]
 rw [Finset.sum_comm]
 have hq_pull : (∑ p ∈ (univ : Finset (Fin 8)).powersetCard 4 ×ˢ (univ : Finset (Fin 8)).powersetCard 4,
     ∑ k : Fin nvec, wCoeff 4 (p.1 ∩ p.2).card *
       (vf k.val (fk0Tab (fk0N G p.1)) * vf k.val (fk0Tab (fk0N G p.2)))) =
     ∑ p ∈ (univ : Finset (Fin 8)).powersetCard 4 ×ˢ (univ : Finset (Fin 8)).powersetCard 4,
       wCoeff 4 (p.1 ∩ p.2).card * q (fk0Tab (fk0N G p.1)) (fk0Tab (fk0N G p.2)) := by
   refine sum_congr rfl fun p _ => ?_
   rw [← mul_sum, hq _ (hfk _) _ (hfk _)]
 rw [hq_pull, Finset.sum_product]
 have hsub := sub4Data_ok
 have hlen : sub4Data.length = 70 := by decide
 have h2sum : ∀ F : Finset (Fin 8) → Finset (Fin 8) → ℤ,
     (∑ A ∈ (univ : Finset (Fin 8)).powersetCard 4, ∑ B ∈ (univ : Finset (Fin 8)).powersetCard 4, F A B) =
     ∑ i ∈ Finset.range 70, ∑ j ∈ Finset.range 70,
       let a := sub4Data[i]!; let b := sub4Data[j]!
       F {a.1, a.2.1, a.2.2.1, a.2.2.2.1} {b.1, b.2.1, b.2.2.1, b.2.2.2.1} := by
   intro F
   have h1 : ∀ f : Finset (Fin 8) → ℤ,
       (∑ A ∈ (univ : Finset (Fin 8)).powersetCard 4, f A) =
       ∑ i ∈ Finset.range 70, let a := sub4Data[i]!; f {a.1, a.2.1, a.2.2.1, a.2.2.2.1} := fun f => by
     rw [sum_powersetCard_eq_list sub4Data (fun t => ({t.1, t.2.1, t.2.2.1, t.2.2.2.1} : Finset (Fin 8)))
       _ f hsub.1 hsub.2.1]
     rw [sum_range_eq_list_int]
     have hmap : sub4Data.map (fun t => f {t.1, t.2.1, t.2.2.1, t.2.2.2.1}) =
         (List.range 70).map (fun i => let a := sub4Data[i]!; f {a.1, a.2.1, a.2.2.1, a.2.2.2.1}) := by
       refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
       have hi : i < sub4Data.length := by simp at h1; exact h1
       simp only [List.getElem_map, List.getElem_range, getElem!_pos sub4Data i hi]
     rw [hmap]
   rw [h1]; refine sum_congr rfl fun i _ => h1 _
 rw [h2sum]
 unfold evalS0C
 rw [evalNat_eq]
 have hinter_ok := inter4Tab_ok_nat
 simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hinter_ok
 have hnd_all := hsub.2.2
 simp only [List.all_eq_true, Bool.and_eq_true] at hnd_all
 have hinter_eq : ∀ i < 70, ∀ j < 70,
     inter4Tab (70 * i + j) = (({sub4Data[i]!.1, sub4Data[i]!.2.1, sub4Data[i]!.2.2.1, sub4Data[i]!.2.2.2.1} : Finset (Fin 8)) ∩
       {sub4Data[j]!.1, sub4Data[j]!.2.1, sub4Data[j]!.2.2.1, sub4Data[j]!.2.2.2.1}).card := by
   intro i hi j hj
   rw [hinter_ok i hi j hj]
   have hmem : sub4Data[i]! ∈ sub4Data := by
     rw [getElem!_pos sub4Data i (by omega)]; exact List.getElem_mem (by omega)
   have hnd8 : ([sub4Data[i]!.1.val, sub4Data[i]!.2.1.val, sub4Data[i]!.2.2.1.val, sub4Data[i]!.2.2.2.1.val,
       sub4Data[i]!.2.2.2.2.1.val, sub4Data[i]!.2.2.2.2.2.1.val, sub4Data[i]!.2.2.2.2.2.2.1.val,
       sub4Data[i]!.2.2.2.2.2.2.2.val] : List Nat).Nodup := of_decide_eq_true (hnd_all _ hmem).2
   have hnd4 : ([sub4Data[i]!.1.val, sub4Data[i]!.2.1.val, sub4Data[i]!.2.2.1.val, sub4Data[i]!.2.2.2.1.val] : List Nat).Nodup := by
     simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hnd8 ⊢
     exact ⟨⟨hnd8.1.1, hnd8.1.2.1, hnd8.1.2.2.1⟩, ⟨hnd8.2.1.1, hnd8.2.1.2.1⟩, hnd8.2.2.1.1⟩
   exact inter4Nat_eq_card hnd4
 rw [sumSymMat_eq 70 8 B M 66977280 off _ _ q (fun i _ => Nat.mod_lt _ (by decide)) hqb
   (fun i _ j _ => w4Val_bd _) hM (by omega) hB]
 refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
 have hi' : i < 70 := mem_range.1 hi
 have hj' : j < 70 := mem_range.1 hj
 have hlt4 : (({sub4Data[i]!.1, sub4Data[i]!.2.1, sub4Data[i]!.2.2.1, sub4Data[i]!.2.2.2.1} : Finset (Fin 8)) ∩
     {sub4Data[j]!.1, sub4Data[j]!.2.1, sub4Data[j]!.2.2.1, sub4Data[j]!.2.2.2.1}).card < 5 := by
   have h4 : ({sub4Data[i]!.1, sub4Data[i]!.2.1, sub4Data[i]!.2.2.1, sub4Data[i]!.2.2.2.1} : Finset (Fin 8)).card ≤ 4 :=
     le_trans (card_insert_le _ _) (Nat.succ_le_succ (le_trans (card_insert_le _ _) (Nat.succ_le_succ (le_trans (card_insert_le _ _) (by rw [card_singleton])))))
   exact lt_of_le_of_lt (card_le_card inter_subset_left) (by omega)
 have hw_eq : w4Val (inter4Tab (70 * i + j)) =
     wCoeff 4 (({sub4Data[i]!.1, sub4Data[i]!.2.1, sub4Data[i]!.2.2.1, sub4Data[i]!.2.2.2.1} : Finset (Fin 8)) ∩
       {sub4Data[j]!.1, sub4Data[j]!.2.1, sub4Data[j]!.2.2.1, sub4Data[j]!.2.2.2.1}).card := by
   rw [hinter_eq i hi' j hj']; exact w4Val_eq ⟨_, hlt4⟩
 have hdec : ∀ k < 70, (packBits 3 (sub4Data.map fun t => fk0Tab (fk0C g t.1.val t.2.1.val t.2.2.1.val t.2.2.2.1.val)) / 2 ^ (3 * k)) % 8 =
     fk0Tab (fk0N G {sub4Data[k]!.1, sub4Data[k]!.2.1, sub4Data[k]!.2.2.1, sub4Data[k]!.2.2.2.1}) := by
   intro k hk
   have hlt_l : ∀ x ∈ sub4Data.map (fun t => fk0Tab (fk0C g t.1.val t.2.1.val t.2.2.1.val t.2.2.2.1.val)), x < 2 ^ 3 := by
     intro x hx; rcases List.mem_map.1 hx with ⟨_, _, rfl⟩; exact hfk _
   have hd := dec_packBits 3 _ hlt_l k (by simp [hlen, hk])
   have hmem : sub4Data[k]! ∈ sub4Data := by
     rw [getElem!_pos sub4Data k (by omega)]; exact List.getElem_mem (by omega)
   have hnd8 : ([sub4Data[k]!.1.val, sub4Data[k]!.2.1.val, sub4Data[k]!.2.2.1.val, sub4Data[k]!.2.2.2.1.val,
       sub4Data[k]!.2.2.2.2.1.val, sub4Data[k]!.2.2.2.2.2.1.val, sub4Data[k]!.2.2.2.2.2.2.1.val,
       sub4Data[k]!.2.2.2.2.2.2.2.val] : List Nat).Nodup := of_decide_eq_true (hnd_all _ hmem).2
   have hnd4 : ([sub4Data[k]!.1.val, sub4Data[k]!.2.1.val, sub4Data[k]!.2.2.1.val, sub4Data[k]!.2.2.2.1.val] : List Nat).Nodup := by
     simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hnd8 ⊢
     exact ⟨⟨hnd8.1.1, hnd8.1.2.1, hnd8.1.2.2.1⟩, ⟨hnd8.2.1.1, hnd8.2.1.2.1⟩, hnd8.2.2.1.1⟩
   rw [fk0N_quad_eq hsym hnd4]
   have hget : (sub4Data.map fun t => fk0Tab (fk0C g t.1.val t.2.1.val t.2.2.1.val t.2.2.2.1.val))[k]! =
       fk0Tab (fk0C g sub4Data[k]!.1.val sub4Data[k]!.2.1.val sub4Data[k]!.2.2.1.val sub4Data[k]!.2.2.2.1.val) := by
     rw [getElem!_pos _ k (by simp [hlen, hk]), List.getElem_map, getElem!_pos sub4Data k (by omega)]
   simpa [hget] using hd
 rw [hw_eq, hdec i hi', hdec j hj']
private def foldSumInt {α : Type} (f : α → Int) : List α → Int → Int
 | [], acc => acc
 | x :: xs, acc => evalInt (acc + f x) fun acc' => foldSumInt f xs acc'
private lemma foldSumInt_eq {α : Type} (f : α → Int) :
   ∀ (L : List α) (acc : Int), foldSumInt f L acc = acc + (L.map f).sum
 | [], acc => by simp [foldSumInt]
 | x :: xs, acc => by
   unfold foldSumInt; rw [evalInt_eq, foldSumInt_eq f xs]; simp only [List.map_cons, List.sum_cons]; ring
private def foldSumOptInt {α : Type} (f : α → Option Int) : List α → Int → Option Int
 | [], acc => some acc
 | x :: xs, acc =>
   match f x with
   | none => none
   | some v => evalInt (acc + v) fun acc' => foldSumOptInt f xs acc'
private lemma foldSumOptInt_sound {α : Type} (f : α → Option Int) (g : α → Int) :
   ∀ (L : List α) (acc s : Int),
     (∀ x ∈ L, ∀ v, f x = some v → g x = v) →
     foldSumOptInt f L acc = some s → acc + (L.map g).sum = s
 | [], acc, s, _, h => by simp [foldSumOptInt] at h; simp [h]
 | x :: xs, acc, s, hfg, h => by
   unfold foldSumOptInt at h
   cases hfx : f x with
   | none => simp [hfx] at h
   | some v =>
     simp only [hfx, evalInt_eq] at h
     have hgx : g x = v := hfg x (List.mem_cons_self ..) v hfx
     have htail := foldSumOptInt_sound f g xs (acc + v) s (fun y hy => hfg y (List.mem_cons_of_mem _ hy)) h
     simp only [List.map_cons, List.sum_cons, hgx]; linarith
private def fk2C (g u v a b c : Nat) : Nat :=
 let eab := if adj8 g a b then 1 else 0
 let eac := if adj8 g a c then 1 else 0
 let ebc := if adj8 g b c then 1 else 0
 let ca := ((if adj8 g a u then 1 else 0) + 2 * (if adj8 g a v then 1 else 0)) * 3 + (eab + eac)
 let cb := ((if adj8 g b u then 1 else 0) + 2 * (if adj8 g b v then 1 else 0)) * 3 + (eab + ebc)
 let cc := ((if adj8 g c u then 1 else 0) + 2 * (if adj8 g c v then 1 else 0)) * 3 + (eac + ebc)
 let p := sort3Nat ca cb cc
 (p.1 * 12 + p.2.1) * 12 + p.2.2
private lemma fk2C_lt (g u v a b c : Nat) : fk2C g u v a b c < 1728 := by
 unfold fk2C; dsimp only
 have hs : ∀ x y z : Nat, x < 12 → y < 12 → z < 12 →
     ((sort3Nat x y z).1 * 12 + (sort3Nat x y z).2.1) * 12 + (sort3Nat x y z).2.2 < 1728 := by
   intro x y z hx hy hz; unfold sort3Nat; split_ifs <;> dsimp only <;> omega
 apply hs <;> (split_ifs <;> omega)
private def key3 (x y z : Nat) : Nat := Nat.add (Nat.mul (Nat.add (Nat.mul x 12) y) 12) z
private def srt3 (a b c : Nat) : Nat :=
 cond (Nat.ble a b) (cond (Nat.ble b c) (key3 a b c) (cond (Nat.ble a c) (key3 a c b) (key3 c a b)))
   (cond (Nat.ble a c) (key3 b a c) (cond (Nat.ble b c) (key3 b c a) (key3 c b a)))
private lemma srt3_eq (a b c : Nat) :
   srt3 a b c = ((sort3Nat a b c).1 * 12 + (sort3Nat a b c).2.1) * 12 + (sort3Nat a b c).2.2 := by
 unfold srt3 sort3Nat; simp only [Bool.cond_eq_ite, Nat.ble_eq]; split_ifs <;> rfl
private def fk2F (g u v a b c : Nat) : Nat :=
 evalNat (Nat.add (Nat.mul (Nat.add (bit8 g a u) (Nat.mul 2 (bit8 g a v))) 3) (Nat.add (bit8 g a b) (bit8 g a c))) fun ca =>
 evalNat (Nat.add (Nat.mul (Nat.add (bit8 g b u) (Nat.mul 2 (bit8 g b v))) 3) (Nat.add (bit8 g a b) (bit8 g b c))) fun cb =>
 evalNat (Nat.add (Nat.mul (Nat.add (bit8 g c u) (Nat.mul 2 (bit8 g c v))) 3) (Nat.add (bit8 g a c) (bit8 g b c))) fun cc =>
 srt3 ca cb cc
private lemma fk2F_eq (g u v a b c : Nat) : fk2F g u v a b c = fk2C g u v a b c := by
 unfold fk2F fk2C; simp only [evalNat_eq, srt3_eq, bit8_ite]; rfl
private lemma fk2N_triple_eq_C {g : Nat} (hsym : isSymLoopless 8 g = true) (r : Fin 2 ↪ Fin 8)
   {a b c : Fin 8} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
   fk2N (graphOfNat 8 g) r {a, b, c} = fk2C g (r 0).val (r 1).val a.val b.val c.val := by
 rw [fk2N_triple_eq (graphOfNat 8 g) r hab hac hbc]
 have hG := fun x y : Fin 8 => graphOfNat_adj_iff hsym x y
 have hsymA : ∀ x y : Fin 8, adj8 g x.val y.val = adj8 g y.val x.val := fun x y => by
   have h1 := (graphOfNat 8 g).adj_comm x y
   rw [hG, hG] at h1; cases hx : adj8 g x.val y.val <;> cases hy : adj8 g y.val x.val <;> simp_all
 have hirr : ∀ x : Fin 8, ¬ (graphOfNat 8 g).Adj x x := fun x => (graphOfNat 8 g).loopless.irrefl x
 have hdeg : ∀ u : Fin 8, (∑ y ∈ ({a, b, c} : Finset (Fin 8)), if (graphOfNat 8 g).Adj u y then 1 else 0) =
     (if (graphOfNat 8 g).Adj u a then 1 else 0) + (if (graphOfNat 8 g).Adj u b then 1 else 0) +
     (if (graphOfNat 8 g).Adj u c then 1 else 0) := fun u => by
   rw [sum_insert (by simp [hab, hac]), sum_insert (by simp [hbc]), sum_singleton]; ring
 unfold fk2C; dsimp only
 rw [hdeg a, hdeg b, hdeg c]
 simp only [hirr, ↓reduceIte, hG, hsymA b a, hsymA c a, hsymA c b, zero_add, add_zero]
private def w3Val (t : Nat) : Int :=
 match t with | 0 => 209304 | 1 => 12312 | 2 => 1368 | _ => 216
private lemma w3Val_eq : ∀ t : Fin 4, w3Val t.val = wCoeff 3 t.val := by decide
private lemma w3Val_bd (t : Nat) : 0 ≤ w3Val t ∧ w3Val t ≤ 209304 := by
 unfold w3Val; split <;> norm_num
private def get6 (r0 r1 r2 r3 r4 r5 : Fin 8) (i : Fin 6) : Fin 8 :=
 match i.val with | 0 => r0 | 1 => r1 | 2 => r2 | 3 => r3 | 4 => r4 | _ => r5
private lemma get6_inj {r0 r1 r2 r3 r4 r5 : Fin 8}
   (hnd : ([r0.val, r1.val, r2.val, r3.val, r4.val, r5.val] : List Nat).Nodup) :
   Function.Injective (get6 r0 r1 r2 r3 r4 r5) := by
 simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hnd
 intro i j hij
 fin_cases i <;> fin_cases j <;> simp only [get6] at hij <;> try rfl
 all_goals
   exfalso
   exact absurd (congrArg Fin.val hij) (by tauto)
private def evalS2Step (B : Nat) (off : Int) (σEdge : Bool) (fk2Tab : Nat → Nat) (q : Nat → Nat → Int) (g : Nat)
   (t : Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8) : Int :=
 let (u, v, r0, r1, r2, r3, r4, r5) := t
 if adj8 g u.val v.val != σEdge then 0
 else
   let get := get6 r0 r1 r2 r3 r4 r5
   let fp := packBits 6 (triple6Data.map fun p =>
     fk2Tab (fk2F g u.val v.val (get p.1).val (get p.2.1).val (get p.2.2).val))
   evalNat fp fun fp =>
     sumSymMat 20 64 B off (fun i j => w3Val (inter3Tab (20 * i + j))) (fun i => (fp / 2 ^ (6 * i)) % 64) q
private def evalS2C (B : Nat) (off : Int) (σEdge : Bool) (fk2Tab : Nat → Nat) (q : Nat → Nat → Int) (g : Nat) : Int :=
 foldSumInt (evalS2Step B off σEdge fk2Tab q g) sub2Data 0
private lemma sos8_s2_q_aut (σNat nf nvec : Nat)
   (vf : Nat → Nat → Int) (afSwap : Nat → Nat)
   (omTri : Nat → Nat → Nat) (ov : Nat → Int)
   (h_vf_sent : ∀ k < nvec, vf k nf = 0)
   (h_af_lt : ∀ a < nf, afSwap a < nf) (h_af_sent : afSwap nf = nf)
   (h_af_inv : ∀ a < nf, afSwap (afSwap a) = a)
   (h_om_swap : ∀ a < nf, ∀ b < nf, a ≤ b →
     (if afSwap a ≤ afSwap b then omTri (afSwap a) (afSwap b) else omTri (afSwap b) (afSwap a)) = omTri a b)
   (h_ov_min : ∀ a < nf, ∀ b < nf, a ≤ b →
     pairLex (a, b) ≤ pairLex (pairOrd (afSwap a) (afSwap b)) →
     ov (omTri a b) = (∑ k : Fin nvec, vf k.val a * vf k.val b) +
       (∑ k : Fin nvec, vf k.val (afSwap a) * vf k.val (afSwap b))) :
   let σ := graphOfNat 2 σNat
   let om (a b : Nat) : Nat := if a ≤ b then omTri a b else omTri b a
   let q (a b : Nat) : Int := if a < nf ∧ b < nf then ov (om a b) else 0
   let act2 : Equiv.Perm (Fin 2) → Nat → Nat := fun τ a => if τ 0 = 0 then a else afSwap a
   (∀ a b, q a b = q b a) ∧
   ((univ : Finset (Equiv.Perm (Fin 2))).filter (isAut σ) = {1, Equiv.swap 0 1}) ∧
   (∀ a ≤ nf, ∀ b ≤ nf,
     q a b = ∑ τ ∈ (univ : Finset (Equiv.Perm (Fin 2))).filter (isAut σ),
       ∑ k : Fin nvec, vf k.val (act2 τ a) * vf k.val (act2 τ b)) := by
 intro σ om q act2
 have hq_sym : ∀ a b, q a b = q b a := by
   intro a b; simp only [q, om]; by_cases ha : a < nf <;> by_cases hb : b < nf
   · simp only [ha, hb, and_self, ↓reduceIte]
     by_cases hle : a ≤ b
     · by_cases hba : b ≤ a
       · have hab : a = b := by omega
         rw [hab]
       · simp [hle, hba]
     · have hba : b ≤ a := by omega
       simp [hle, hba]
   · simp [ha, hb]
   · simp [ha, hb]
   · simp [ha, hb]
 have hAut2 : (univ : Finset (Equiv.Perm (Fin 2))).filter (isAut σ) = {1, Equiv.swap 0 1} := by
   ext τ; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
   have hτ_cases : τ = 1 ∨ τ = Equiv.swap 0 1 := by
     by_cases h0 : τ 0 = 0
     · left; ext i; fin_cases i
       · simp [h0]
       · have hne : τ 1 ≠ τ 0 := fun h => absurd (τ.injective h) (by decide)
         rw [h0] at hne; have hv := (τ 1).isLt; have hv0 : (τ 1).val ≠ 0 := fun h => hne (Fin.ext h)
         change (τ 1).val = 1; omega
     · right
       have h01 : τ 0 = 1 := by have hv := (τ 0).isLt; have hv0 : (τ 0).val ≠ 0 := fun h => h0 (Fin.ext h); exact Fin.ext (by omega)
       have h10 : τ 1 = 0 := by
         have hne : τ 1 ≠ τ 0 := fun h => absurd (τ.injective h) (by decide)
         rw [h01] at hne; have hv := (τ 1).isLt; have hv1 : (τ 1).val ≠ 1 := fun h => hne (Fin.ext h)
         exact Fin.ext (by omega)
       ext i; fin_cases i <;> simp [h01, h10]
   constructor
   · intro _; exact hτ_cases
   · rintro (rfl | rfl)
     · intro i j; rfl
     · intro i j; fin_cases i <;> fin_cases j <;> simp [σ.adj_comm]
 have h1neSwap : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := fun h => by
   have := congrArg (fun p : Equiv.Perm (Fin 2) => p 0) h; simp at this
 have hsym_om : ∀ u v, om u v = om v u := fun u v => by
   simp only [om]
   by_cases h1 : u ≤ v <;> by_cases h2 : v ≤ u
   · have huv : u = v := by omega
     rw [huv]
   · simp [h1, h2]
   · simp [h1, h2]
   · omega
 refine ⟨hq_sym, hAut2, ?_⟩
 intro a ha b hb
 by_cases ha' : a < nf
 · by_cases hb' : b < nf
   · simp only [q, ha', hb', and_self, ↓reduceIte]
     have hres := q_orbit_eq_gen σ (fun x y => ∑ k : Fin nvec, vf k.val x * vf k.val y)
       (fun x y => sum_congr rfl fun _ _ => mul_comm _ _)
       act2
       (fun τ ρ _ _ x hx => by
         by_cases hτ : τ 0 = 0 <;> by_cases hρ : ρ 0 = 0
         · have h1 : (ρ * τ) 0 = 0 := by simp [Equiv.Perm.mul_apply, hτ, hρ]
           simp [act2, hτ, hρ, h1]
         · have hρ1 : ρ 0 = 1 := by have := (ρ 0).isLt; have : (ρ 0).val ≠ 0 := fun h => hρ (Fin.ext h); exact Fin.ext (by omega)
           simp [act2, hτ, hρ1]
         · have hτ1 : τ 0 = 1 := by have := (τ 0).isLt; have : (τ 0).val ≠ 0 := fun h => hτ (Fin.ext h); exact Fin.ext (by omega)
           have hρ1 : ρ 1 = 1 := by
             have hne : ρ 1 ≠ ρ 0 := fun h => absurd (ρ.injective h) (by decide)
             rw [hρ] at hne; have := (ρ 1).isLt; have : (ρ 1).val ≠ 0 := fun h => hne (Fin.ext h); exact Fin.ext (by omega)
           simp [act2, hρ, hτ1, hρ1]
         · have hτ1 : τ 0 = 1 := by have := (τ 0).isLt; have : (τ 0).val ≠ 0 := fun h => hτ (Fin.ext h); exact Fin.ext (by omega)
           have hρ0 : ρ 0 = 1 := by have := (ρ 0).isLt; have : (ρ 0).val ≠ 0 := fun h => hρ (Fin.ext h); exact Fin.ext (by omega)
           have hρ1 : ρ 1 = 0 := by
             have hne : ρ 1 ≠ ρ 0 := fun h => absurd (ρ.injective h) (by decide)
             rw [hρ0] at hne; have := (ρ 1).isLt; have : (ρ 1).val ≠ 1 := fun h => hne (Fin.ext h); exact Fin.ext (by omega)
           simp [act2, hρ, hτ1, hρ1, h_af_inv x hx])
       (fun τ _ x hx => by unfold act2; split_ifs; exact hx; exact h_af_lt x hx)
       om hsym_om
       (fun τ _ x hx y hy => by
         unfold act2; split_ifs
         · rfl
         · by_cases hle : x ≤ y
           · simpa [om, hle] using h_om_swap x hx y hy hle
           · have hle' : y ≤ x := by omega
             have hsw := h_om_swap y hy x hx hle'
             rw [hsym_om (afSwap x) (afSwap y), hsym_om x y]; simpa [om, hle'] using hsw)
       ov
       (fun x hx y hy hxy hmin => by
         have hsw_aut : isAut σ (Equiv.swap 0 1) := by
           have : Equiv.swap (0 : Fin 2) 1 ∈ (univ : Finset (Equiv.Perm (Fin 2))).filter (isAut σ) := by
             rw [hAut2]; simp
           exact (mem_filter.1 this).2
         have hm := hmin (Equiv.swap 0 1) hsw_aut
         simp only [act2, Equiv.swap_apply_left, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at hm
         rw [hAut2, sum_pair h1neSwap]
         simp only [om, hxy, ↓reduceIte, act2, Equiv.Perm.one_apply, Equiv.swap_apply_left,
           show (1 : Fin 2) ≠ 0 by decide]
         exact h_ov_min x hx y hy hxy hm)
       a ha' b hb'
     exact hres
   · have hbeq : b = nf := by omega
     rw [hbeq]
     simp only [q, lt_irrefl, and_false, ↓reduceIte]
     symm; refine sum_eq_zero fun τ _ => sum_eq_zero fun k _ => ?_
     have hactb : act2 τ nf = nf := by unfold act2; split_ifs <;> simp [h_af_sent]
     rw [hactb, h_vf_sent k.val k.isLt, mul_zero]
 · have haeq : a = nf := by omega
   rw [haeq]
   simp only [q, lt_irrefl, false_and, ↓reduceIte]
   symm; refine sum_eq_zero fun τ _ => sum_eq_zero fun k _ => ?_
   have hacta : act2 τ nf = nf := by unfold act2; split_ifs <;> simp [h_af_sent]
   rw [hacta, h_vf_sent k.val k.isLt, zero_mul]
set_option maxHeartbeats 800000 in
private lemma sos8_s2_eval_eq (σNat nf nvec : Nat) (hsymσ : isSymLoopless 2 σNat = true)
   (hnf64 : nf < 64)
   (fk2Tab : Nat → Nat) (vf : Nat → Nat → Int) (afSwap : Nat → Nat)
   (omTri : Nat → Nat → Nat) (ov : Nat → Int)
   (h_fk_lt : ∀ fk < 1728, fk2Tab fk ≤ nf)
   (h_vf_sent : ∀ k < nvec, vf k nf = 0)
   (h_af_lt : ∀ a < nf, afSwap a < nf) (h_af_sent : afSwap nf = nf)
   (h_af_inv : ∀ a < nf, afSwap (afSwap a) = a)
   (h_fk_aut : ∀ t0 < 12, ∀ t1 < 12, ∀ t2 < 12, t0 ≤ t1 → t1 ≤ t2 →
     fk2Tab (actKey2 (Equiv.swap 0 1) ((t0 * 12 + t1) * 12 + t2)) =
       afSwap (fk2Tab ((t0 * 12 + t1) * 12 + t2)))
   (h_om_swap : ∀ a < nf, ∀ b < nf, a ≤ b →
     (if afSwap a ≤ afSwap b then omTri (afSwap a) (afSwap b) else omTri (afSwap b) (afSwap a)) = omTri a b)
   (h_ov_min : ∀ a < nf, ∀ b < nf, a ≤ b →
     pairLex (a, b) ≤ pairLex (pairOrd (afSwap a) (afSwap b)) →
     ov (omTri a b) = (∑ k : Fin nvec, vf k.val a * vf k.val b) +
       (∑ k : Fin nvec, vf k.val (afSwap a) * vf k.val (afSwap b)))
   (B M : Nat) (off : Int)
   (hqb : ∀ a < 64, ∀ b < 64, 0 ≤ (if a < nf ∧ b < nf then ov (if a ≤ b then omTri a b else omTri b a) else 0) + off ∧
     (if a < nf ∧ b < nf then ov (if a ≤ b then omTri a b else omTri b a) else 0) + off ≤ M)
   (hM : 20 * 209304 ≤ M) (hB : 20 * 64 * (M * M) < B)
   {g : Nat} (hsym : isSymLoopless 8 g = true) :
   let om (a b : Nat) : Nat := if a ≤ b then omTri a b else omTri b a
   let q (a b : Nat) : Int := if a < nf ∧ b < nf then ov (om a b) else 0
   (∑ k : Fin nvec, ∑ π : Equiv.Perm (Fin 8),
     F_sos8 (s := 2) (d := 3) rfl (graphOfNat 2 σNat)
       (fun G S => vf k.val (fk2Tab (fk2N G (Fin.castLEEmb (by decide)) S))) ((graphOfNat 8 g).comap π)) =
     evalS2C B off (adj8 σNat 0 1) fk2Tab q g := by
 intro om q
 set G := graphOfNat 8 g
 set σ := graphOfNat 2 σNat
 let act2 : Equiv.Perm (Fin 2) → Nat → Nat := fun τ a => if τ 0 = 0 then a else afSwap a
 obtain ⟨hq_sym, hAut2, hq_aut⟩ := sos8_s2_q_aut σNat nf nvec vf afSwap omTri ov h_vf_sent h_af_lt h_af_sent h_af_inv h_om_swap h_ov_min
 have hstep : ∀ k : Fin nvec,
     (∑ π : Equiv.Perm (Fin 8), F_sos8 (s := 2) (d := 3) rfl σ
       (fun G' S => vf k.val (fk2Tab (fk2N G' (Fin.castLEEmb (by decide)) S))) (G.comap π)) =
     ∑ r ∈ (univ : Finset (Fin 2 ↪ Fin 8)).filter (fun r => ∀ i j : Fin 2, G.Adj (r i) (r j) ↔ σ.Adj i j),
       ∑ p ∈ (univ.image r)ᶜ.powersetCard 3 ×ˢ (univ.image r)ᶜ.powersetCard 3,
         wCoeff 3 (p.1 ∩ p.2).card * (vf k.val (fk2Tab (fk2N G r p.1)) * vf k.val (fk2Tab (fk2N G r p.2))) := by
   intro k
   exact symm_sos8_eq (s := 2) (d := 3) rfl G σ
     (fun G' S => vf k.val (fk2Tab (fk2N G' (Fin.castLEEmb (by decide)) S)))
     (fun r S => vf k.val (fk2Tab (fk2N G r S)))
     (fun g' S _ => by rw [fk2N_comap])
 simp_rw [hstep]
 rw [Finset.sum_comm]
 let embOfSub2 : Finset (Fin 8) → Option (Fin 2 ↪ Fin 8) := fun S =>
   if h : ∃ u v : Fin 8, u ≠ v ∧ S = {u, v} ∧ (G.Adj u v ↔ σ.Adj 0 1) then
     let u := h.choose; let v := h.choose_spec.choose
     some ⟨fun i => if i = 0 then u else v, fun a b hab => by
       have huv : u ≠ v := h.choose_spec.choose_spec.1
       fin_cases a <;> fin_cases b
       · rfl
       · exact absurd hab huv
       · exact absurd hab.symm huv
       · rfl⟩
   else none
 have h_some2 : ∀ S ∈ (univ : Finset (Fin 8)).powersetCard 2, ∀ r0 : Fin 2 ↪ Fin 8,
     embOfSub2 S = some r0 →
       Finset.univ.image r0 = S ∧ ∀ i j : Fin 2, G.Adj (r0 i) (r0 j) ↔ σ.Adj i j := by
   intro S _ r0 hr0
   by_cases h : ∃ u v : Fin 8, u ≠ v ∧ S = {u, v} ∧ (G.Adj u v ↔ σ.Adj 0 1)
   · simp only [embOfSub2, h, ↓reduceDIte, Option.some.injEq] at hr0; subst hr0
     obtain ⟨huv, hS, hadj⟩ := h.choose_spec.choose_spec
     refine ⟨?_, ?_⟩
     · have hEq : Finset.univ.image (⟨fun i : Fin 2 => if i = 0 then h.choose else h.choose_spec.choose,
           by intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab huv | exact absurd hab.symm huv⟩ : Fin 2 ↪ Fin 8) =
           {h.choose, h.choose_spec.choose} := by
         ext x; simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
         constructor
         · rintro ⟨i, rfl⟩; fin_cases i <;> simp
         · rintro (rfl | rfl)
           · exact ⟨0, by simp⟩
           · exact ⟨1, by simp⟩
       exact hEq.trans hS.symm
     · intro i j; fin_cases i <;> fin_cases j
       · simp [SimpleGraph.irrefl]
       · exact hadj
       · change G.Adj h.choose_spec.choose h.choose ↔ σ.Adj 1 0
         exact (G.adj_comm _ _).trans (hadj.trans (σ.adj_comm _ _))
       · simp [SimpleGraph.irrefl]
   · simp [embOfSub2, h] at hr0
 have h_none2 : ∀ S ∈ (univ : Finset (Fin 8)).powersetCard 2, embOfSub2 S = none →
     ¬ ∃ r : Fin 2 ↪ Fin 8, Finset.univ.image r = S ∧ ∀ i j : Fin 2, G.Adj (r i) (r j) ↔ σ.Adj i j := by
   intro S _ hno ⟨r, hrS, hrAdj⟩
   have hex : ∃ u v : Fin 8, u ≠ v ∧ S = {u, v} ∧ (G.Adj u v ↔ σ.Adj 0 1) := by
     refine ⟨r 0, r 1, fun heq => absurd (r.injective heq) (by decide), ?_, hrAdj 0 1⟩
     rw [← hrS]; ext x; simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
     constructor
     · rintro ⟨i, rfl⟩; fin_cases i <;> simp
     · rintro (rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩
   simp [embOfSub2, hex] at hno
 rw [sum_emb_by_subset_aut G σ _ embOfSub2 h_some2 h_none2]
 have hsub2 := sub2Data_ok
 rw [sum_powersetCard_eq_list sub2Data (fun t => ({t.1, t.2.1} : Finset (Fin 8))) _ _ hsub2.1 hsub2.2.1]
 unfold evalS2C; rw [foldSumInt_eq, zero_add]
 congr 1
 refine List.map_congr_left fun t ht => ?_
 have hok_t := (List.all_eq_true.1 hsub2.2.2 t ht)
 simp only [Bool.and_eq_true, beq_iff_eq] at hok_t
 obtain ⟨hcompl_t, hnd_t⟩ := hok_t
 have hnd8 : ([t.1.val, t.2.1.val, t.2.2.1.val, t.2.2.2.1.val, t.2.2.2.2.1.val, t.2.2.2.2.2.1.val,
     t.2.2.2.2.2.2.1.val, t.2.2.2.2.2.2.2.val] : List Nat).Nodup := of_decide_eq_true hnd_t
 have huv : t.1 ≠ t.2.1 := by
   intro h; simp only [List.nodup_cons, List.mem_cons] at hnd8; exact hnd8.1 (Or.inl (congrArg Fin.val h))
 unfold evalS2Step; dsimp only; simp only [fk2F_eq]
 by_cases hadj : adj8 g t.1.val t.2.1.val = adj8 σNat 0 1
 · have hiff : G.Adj t.1 t.2.1 ↔ σ.Adj 0 1 := by
     rw [graphOfNat_adj_iff hsym, graphOfNat_adj_iff hsymσ]; simp [hadj]
   have hex : ∃ u v : Fin 8, u ≠ v ∧ ({t.1, t.2.1} : Finset (Fin 8)) = {u, v} ∧ (G.Adj u v ↔ σ.Adj 0 1) :=
     ⟨t.1, t.2.1, huv, rfl, hiff⟩
   have hemb_some : ∃ r0 : Fin 2 ↪ Fin 8, embOfSub2 {t.1, t.2.1} = some r0 := by
     unfold embOfSub2; simp only [hex, ↓reduceDIte]; exact ⟨_, rfl⟩
   obtain ⟨r0, hr0⟩ := hemb_some
   obtain ⟨hr0S, hr0Adj⟩ := h_some2 {t.1, t.2.1} (by rw [← hsub2.2.1]; exact List.mem_toFinset.2 (List.mem_map.2 ⟨t, ht, rfl⟩)) r0 hr0
   simp only [hr0, bne_iff_ne, ne_eq, hadj, not_true_eq_false, ↓reduceIte, evalNat_eq]
   let rT : Fin 2 ↪ Fin 8 := ⟨fun i => if i = 0 then t.1 else t.2.1, fun a b hab => by
     fin_cases a <;> fin_cases b
     · rfl
     · exact absurd hab huv
     · exact absurd hab.symm huv
     · rfl⟩
   have hrTS : Finset.univ.image rT = {t.1, t.2.1} := by
     ext x; simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton, rT]
     exact ⟨fun ⟨i, hi⟩ => by fin_cases i <;> [exact Or.inl hi.symm; exact Or.inr hi.symm],
       fun hx => by rcases hx with rfl | rfl; exact ⟨0, rfl⟩; exact ⟨1, rfl⟩⟩
   have hshift : (∑ τ ∈ (univ : Finset (Equiv.Perm (Fin 2))).filter (isAut σ),
       ∑ k : Fin nvec, ∑ p ∈ (univ.image (τ.toEmbedding.trans r0))ᶜ.powersetCard 3 ×ˢ
           (univ.image (τ.toEmbedding.trans r0))ᶜ.powersetCard 3,
         wCoeff 3 (p.1 ∩ p.2).card * (vf k.val (fk2Tab (fk2N G (τ.toEmbedding.trans r0) p.1)) *
           vf k.val (fk2Tab (fk2N G (τ.toEmbedding.trans r0) p.2)))) =
     ∑ p ∈ ({t.1, t.2.1} : Finset (Fin 8))ᶜ.powersetCard 3 ×ˢ ({t.1, t.2.1} : Finset (Fin 8))ᶜ.powersetCard 3,
       wCoeff 3 (p.1 ∩ p.2).card * q (fk2Tab (fk2N G rT p.1)) (fk2Tab (fk2N G rT p.2)) := by
     have himg_τ : ∀ τ : Equiv.Perm (Fin 2), Finset.univ.image (τ.toEmbedding.trans r0) = {t.1, t.2.1} := by
       intro τ; rw [← hr0S]; ext x; simp only [mem_image, mem_univ, true_and, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
       exact ⟨fun ⟨i, hi⟩ => ⟨τ i, hi⟩, fun ⟨j, hj⟩ => ⟨τ.symm j, by simpa using hj⟩⟩
     have hswap_r : ∃ ρ : Equiv.Perm (Fin 2), isAut σ ρ ∧ ρ.toEmbedding.trans rT = r0 := by
       have h0m : r0 0 ∈ ({t.1, t.2.1} : Finset (Fin 8)) := hr0S ▸ mem_image_of_mem r0 (mem_univ 0)
       have h1m : r0 1 ∈ ({t.1, t.2.1} : Finset (Fin 8)) := hr0S ▸ mem_image_of_mem r0 (mem_univ 1)
       have h01 : r0 0 ≠ r0 1 := fun h => absurd (r0.injective h) (by decide)
       simp only [mem_insert, mem_singleton] at h0m h1m
       rcases h0m with h0m | h0m
       · have h1m' : r0 1 = t.2.1 := by rcases h1m with h1m | h1m; exact absurd (h0m.trans h1m.symm) h01; exact h1m
         refine ⟨1, fun _ _ => Iff.rfl, ?_⟩
         apply DFunLike.ext; intro i; fin_cases i
         · exact h0m.symm
         · exact h1m'.symm
       · have h1m' : r0 1 = t.1 := by rcases h1m with h1m | h1m; exact h1m; exact absurd (h0m.trans h1m.symm) h01
         refine ⟨Equiv.swap 0 1, ?_, ?_⟩
         · have : Equiv.swap (0 : Fin 2) 1 ∈ (univ : Finset (Equiv.Perm (Fin 2))).filter (isAut σ) := by rw [hAut2]; simp
           exact (mem_filter.1 this).2
         · apply DFunLike.ext; intro i; fin_cases i
           · exact h0m.symm
           · exact h1m'.symm
     obtain ⟨ρ, hρ, hρeq⟩ := hswap_r
     simp_rw [himg_τ]
     have hreidx : (∑ τ ∈ (univ : Finset (Equiv.Perm (Fin 2))).filter (isAut σ),
         ∑ k : Fin nvec, ∑ p ∈ ({t.1, t.2.1} : Finset (Fin 8))ᶜ.powersetCard 3 ×ˢ ({t.1, t.2.1} : Finset (Fin 8))ᶜ.powersetCard 3,
           wCoeff 3 (p.1 ∩ p.2).card * (vf k.val (fk2Tab (fk2N G (τ.toEmbedding.trans r0) p.1)) *
             vf k.val (fk2Tab (fk2N G (τ.toEmbedding.trans r0) p.2)))) =
       ∑ τ ∈ (univ : Finset (Equiv.Perm (Fin 2))).filter (isAut σ),
         ∑ k : Fin nvec, ∑ p ∈ ({t.1, t.2.1} : Finset (Fin 8))ᶜ.powersetCard 3 ×ˢ ({t.1, t.2.1} : Finset (Fin 8))ᶜ.powersetCard 3,
           wCoeff 3 (p.1 ∩ p.2).card * (vf k.val (fk2Tab (fk2N G (τ.toEmbedding.trans rT) p.1)) *
             vf k.val (fk2Tab (fk2N G (τ.toEmbedding.trans rT) p.2))) := by
       refine Finset.sum_nbij' (fun τ => ρ * τ) (fun τ => ρ⁻¹ * τ) ?_ ?_ ?_ ?_ ?_
       · intro τ hτ; exact mem_filter.2 ⟨mem_univ _, isAut_mul hρ (mem_filter.1 hτ).2⟩
       · intro τ hτ; exact mem_filter.2 ⟨mem_univ _, isAut_mul (isAut_inv hρ) (mem_filter.1 hτ).2⟩
       · intro τ _; simp
       · intro τ _; simp
       · intro τ _; have hcomp : (ρ * τ).toEmbedding.trans rT = τ.toEmbedding.trans r0 := by
           ext i; simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.Perm.mul_apply, ← hρeq]
         rw [hcomp]
     rw [hreidx]
     simp_rw [Finset.sum_comm (s := (univ : Finset (Fin nvec)))]
     rw [Finset.sum_comm]
     refine sum_congr rfl fun p hp => ?_
     have hc1 : p.1.card = 3 := (mem_powersetCard.1 (mem_product.1 hp).1).2
     have hc2 : p.2.card = 3 := (mem_powersetCard.1 (mem_product.1 hp).2).2
     have hfk_bound : ∀ A : Finset (Fin 8), A.card = 3 →
         fk2N G rT A < 1728 ∧ ∀ τ : Equiv.Perm (Fin 2),
           fk2Tab (fk2N G (τ.toEmbedding.trans rT) A) = act2 τ (fk2Tab (fk2N G rT A)) := by
       intro A hAc
       rcases Finset.card_eq_three.1 hAc with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
       have hlt_c : ∀ w ∈ ({x, y, z} : Finset (Fin 8)),
           ((if G.Adj w (rT 0) then 1 else 0) + 2 * (if G.Adj w (rT 1) then 1 else 0)) * 3 +
             (∑ v ∈ ({x, y, z} : Finset (Fin 8)), if G.Adj w v then 1 else 0) < 12 := by
         intro w hw
         have hadd := Finset.add_sum_erase ({x, y, z} : Finset (Fin 8)) (fun v => if G.Adj w v then 1 else 0) hw
         have h0 : (if G.Adj w w then 1 else 0) = 0 := by simp [SimpleGraph.irrefl]
         have hle2 : (∑ v ∈ ({x, y, z} : Finset (Fin 8)).erase w, if G.Adj w v then 1 else 0) ≤ 2 := by
           calc _ ≤ ∑ _ ∈ ({x, y, z} : Finset (Fin 8)).erase w, 1 := sum_le_sum fun _ _ => by split_ifs <;> omega
             _ = (({x, y, z} : Finset (Fin 8)).erase w).card := by simp
             _ = 2 := by rw [card_erase_of_mem hw, hAc]
         split_ifs <;> omega
       have hcx := hlt_c x (by simp); have hcy := hlt_c y (by simp); have hcz := hlt_c z (by simp)
       rw [fk2N_triple_eq G rT hxy hxz hyz]
       set p3 := sort3Nat _ _ _
       have hps := multiset_sort_triple
         (((if G.Adj x (rT 0) then 1 else 0) + 2 * (if G.Adj x (rT 1) then 1 else 0)) * 3 +
           ∑ v ∈ ({x, y, z} : Finset (Fin 8)), if G.Adj x v then 1 else 0)
         (((if G.Adj y (rT 0) then 1 else 0) + 2 * (if G.Adj y (rT 1) then 1 else 0)) * 3 +
           ∑ v ∈ ({x, y, z} : Finset (Fin 8)), if G.Adj y v then 1 else 0)
         (((if G.Adj z (rT 0) then 1 else 0) + 2 * (if G.Adj z (rT 1) then 1 else 0)) * 3 +
           ∑ v ∈ ({x, y, z} : Finset (Fin 8)), if G.Adj z v then 1 else 0)
       have hpw : ([p3.1, p3.2.1, p3.2.2] : List Nat).Pairwise (· ≤ ·) := by
         rw [← hps]; exact Multiset.pairwise_sort _ _
       simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
         forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hpw
       have hmem_p : ∀ a, a ∈ ([p3.1, p3.2.1, p3.2.2] : List Nat) → a < 12 := by
         intro a ha
         have h1 : a ∈ (↑([p3.1, p3.2.1, p3.2.2] : List Nat) : Multiset Nat) := ha
         rw [← hps, Multiset.sort_eq (r := (· ≤ ·))] at h1
         simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h1
         rcases h1 with rfl | rfl | rfl <;> assumption
       have hp1 : p3.1 < 12 := hmem_p p3.1 (by simp)
       have hp2 : p3.2.1 < 12 := hmem_p p3.2.1 (by simp)
       have hp3 : p3.2.2 < 12 := hmem_p p3.2.2 (by simp)
       refine ⟨by omega, fun τ => ?_⟩
       rw [fk2N_aut G rT τ hAc, fk2N_triple_eq G rT hxy hxz hyz]
       by_cases h0 : τ 0 = 0
       · simp only [actKey2, act2, h0, ↓reduceIte]; rfl
       · have hact : actKey2 τ ((p3.1 * 12 + p3.2.1) * 12 + p3.2.2) =
             actKey2 (Equiv.swap 0 1) ((p3.1 * 12 + p3.2.1) * 12 + p3.2.2) := by
           simp [actKey2, h0]
         rw [hact, h_fk_aut p3.1 hp1 p3.2.1 hp2 p3.2.2 hp3 hpw.1.1 hpw.2.1]
         simp [act2, h0]
     obtain ⟨h1lt, h1aut⟩ := hfk_bound p.1 hc1
     obtain ⟨h2lt, h2aut⟩ := hfk_bound p.2 hc2
     simp_rw [← mul_sum]
     congr 1
     rw [show q (fk2Tab (fk2N G rT p.1)) (fk2Tab (fk2N G rT p.2)) = _ from
       hq_aut _ (h_fk_lt _ h1lt) _ (h_fk_lt _ h2lt)]
     refine sum_congr rfl fun τ _ => sum_congr rfl fun k _ => ?_
     rw [h1aut τ, h2aut τ]
   rw [hshift]
   have hget_inj : Function.Injective (get6 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2) :=
     get6_inj (List.nodup_cons.1 (List.nodup_cons.1 hnd8).2).2
   let rem : Fin 6 ↪ Fin 8 := ⟨get6 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2, hget_inj⟩
   have hrem_img : Finset.univ.image rem = ({t.1, t.2.1} : Finset (Fin 8))ᶜ := by
     rw [hcompl_t]; ext x; simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
     constructor
     · rintro ⟨i, rfl⟩; fin_cases i <;> simp [rem, get6]
     · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
       · exact ⟨0, rfl⟩
       · exact ⟨1, rfl⟩
       · exact ⟨2, rfl⟩
       · exact ⟨3, rfl⟩
       · exact ⟨4, rfl⟩
       · exact ⟨5, rfl⟩
   rw [sum_powersetCard_image rem ({t.1, t.2.1} : Finset (Fin 8)) hrem_img
     (fun A B => wCoeff 3 (A ∩ B).card * q (fk2Tab (fk2N G rT A)) (fk2Tab (fk2N G rT B)))]
   rw [Finset.sum_product]
   have htr := triple6Data_ok
   have hlen3 : triple6Data.length = 20 := by decide
   have h2sum3 : ∀ F : Finset (Fin 6) → Finset (Fin 6) → ℤ,
       (∑ A ∈ (univ : Finset (Fin 6)).powersetCard 3, ∑ B ∈ (univ : Finset (Fin 6)).powersetCard 3, F A B) =
       ∑ i ∈ Finset.range 20, ∑ j ∈ Finset.range 20,
         let a := triple6Data[i]!; let b := triple6Data[j]!
         F {a.1, a.2.1, a.2.2} {b.1, b.2.1, b.2.2} := by
     intro F
     have h1 : ∀ f : Finset (Fin 6) → ℤ,
         (∑ A ∈ (univ : Finset (Fin 6)).powersetCard 3, f A) =
         ∑ i ∈ Finset.range 20, let a := triple6Data[i]!; f {a.1, a.2.1, a.2.2} := fun f => by
       rw [sum_powersetCard_eq_list triple6Data (fun p => ({p.1, p.2.1, p.2.2} : Finset (Fin 6)))
         _ f htr.1 htr.2.1, sum_range_eq_list_int]
       have hmap : triple6Data.map (fun p => f {p.1, p.2.1, p.2.2}) =
           (List.range 20).map (fun i => let a := triple6Data[i]!; f {a.1, a.2.1, a.2.2}) := by
         refine List.ext_getElem (by simp [hlen3]) fun i h1 h2 => ?_
         have hi : i < triple6Data.length := by simp at h1; exact h1
         simp only [List.getElem_map, List.getElem_range, getElem!_pos triple6Data i hi]
       rw [hmap]
     rw [h1]; refine sum_congr rfl fun i _ => h1 _
   rw [h2sum3]
   have hi3 := inter3Tab_ok_nat
   simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hi3
   have htr_ne := htr.2.2
   simp only [List.all_eq_true, Bool.and_eq_true, bne_iff_ne] at htr_ne
   have hinter3_eq : ∀ i < 20, ∀ j < 20,
       inter3Tab (20 * i + j) = (({triple6Data[i]!.1, triple6Data[i]!.2.1, triple6Data[i]!.2.2} : Finset (Fin 6)) ∩
         {triple6Data[j]!.1, triple6Data[j]!.2.1, triple6Data[j]!.2.2}).card := by
     intro i hi j hj
     rw [hi3 i hi j hj]
     have hmem : triple6Data[i]! ∈ triple6Data := by
       rw [getElem!_pos triple6Data i (by omega)]; exact List.getElem_mem (by omega)
     have hne := htr_ne _ hmem
     exact inter3Nat_eq_card hne.1.1 hne.1.2 hne.2
   rw [sumSymMat_eq 20 64 B M 209304 off _ _ q (fun i _ => Nat.mod_lt _ (by decide)) hqb
     (fun i _ j _ => w3Val_bd _) hM (by omega) hB]
   refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
   have hi' : i < 20 := mem_range.1 hi; have hj' : j < 20 := mem_range.1 hj
   have hcard_inter : ((({triple6Data[i]!.1, triple6Data[i]!.2.1, triple6Data[i]!.2.2} : Finset (Fin 6)).image rem) ∩
       (({triple6Data[j]!.1, triple6Data[j]!.2.1, triple6Data[j]!.2.2} : Finset (Fin 6)).image rem)).card =
       (({triple6Data[i]!.1, triple6Data[i]!.2.1, triple6Data[i]!.2.2} : Finset (Fin 6)) ∩
       {triple6Data[j]!.1, triple6Data[j]!.2.1, triple6Data[j]!.2.2}).card := by
     rw [← Finset.image_inter _ _ rem.injective, card_image_of_injective _ rem.injective]
   have hlt3 : (({triple6Data[i]!.1, triple6Data[i]!.2.1, triple6Data[i]!.2.2} : Finset (Fin 6)) ∩
       {triple6Data[j]!.1, triple6Data[j]!.2.1, triple6Data[j]!.2.2}).card < 4 := by
     have h3 : ({triple6Data[i]!.1, triple6Data[i]!.2.1, triple6Data[i]!.2.2} : Finset (Fin 6)).card ≤ 3 :=
       le_trans (card_insert_le _ _) (Nat.succ_le_succ (le_trans (card_insert_le _ _) (by rw [card_singleton])))
     exact lt_of_le_of_lt (card_le_card inter_subset_left) (by omega)
   have hw3_eq : w3Val (inter3Tab (20 * i + j)) =
       wCoeff 3 ((({triple6Data[i]!.1, triple6Data[i]!.2.1, triple6Data[i]!.2.2} : Finset (Fin 6)).image rem) ∩
         (({triple6Data[j]!.1, triple6Data[j]!.2.1, triple6Data[j]!.2.2} : Finset (Fin 6)).image rem)).card := by
     rw [hcard_inter, hinter3_eq i hi' j hj']; exact w3Val_eq ⟨_, hlt3⟩
   have hdec3 : ∀ k < 20,
       (packBits 6 (triple6Data.map fun p =>
         fk2Tab (fk2C g t.1.val t.2.1.val (rem p.1).val (rem p.2.1).val (rem p.2.2).val)) / 2 ^ (6 * k)) % 64 =
       fk2Tab (fk2N G rT (({triple6Data[k]!.1, triple6Data[k]!.2.1, triple6Data[k]!.2.2} : Finset (Fin 6)).image rem)) := by
     intro k hk
     have hlt_l : ∀ x ∈ triple6Data.map (fun p =>
         fk2Tab (fk2C g t.1.val t.2.1.val (rem p.1).val (rem p.2.1).val (rem p.2.2).val)), x < 2 ^ 6 := by
       intro x hx; rcases List.mem_map.1 hx with ⟨p, _, rfl⟩
       have := h_fk_lt _ (fk2C_lt g t.1.val t.2.1.val (rem p.1).val (rem p.2.1).val (rem p.2.2).val); omega
     have hd := dec_packBits 6 _ hlt_l k (by simp [hlen3, hk])
     have hmem : triple6Data[k]! ∈ triple6Data := by
       rw [getElem!_pos triple6Data k (by omega)]; exact List.getElem_mem (by omega)
     have hne := htr_ne _ hmem
     have himg3 : ({triple6Data[k]!.1, triple6Data[k]!.2.1, triple6Data[k]!.2.2} : Finset (Fin 6)).image rem =
         {rem triple6Data[k]!.1, rem triple6Data[k]!.2.1, rem triple6Data[k]!.2.2} := by
       simp [Finset.image_insert, Finset.image_singleton]
     rw [himg3, fk2N_triple_eq_C hsym rT (fun h => hne.1.1 (rem.injective h))
       (fun h => hne.1.2 (rem.injective h)) (fun h => hne.2 (rem.injective h))]
     have hget : (triple6Data.map fun p =>
         fk2Tab (fk2C g t.1.val t.2.1.val (rem p.1).val (rem p.2.1).val (rem p.2.2).val))[k]! =
         fk2Tab (fk2C g (rT 0).val (rT 1).val (rem triple6Data[k]!.1).val (rem triple6Data[k]!.2.1).val (rem triple6Data[k]!.2.2).val) := by
       rw [getElem!_pos _ k (by simp [hlen3, hk]), List.getElem_map, getElem!_pos triple6Data k (by omega)]; rfl
     rw [hget] at hd; exact hd
   dsimp only [rem, Function.Embedding.coeFn_mk] at hdec3
   dsimp only
   rw [hw3_eq, hdec3 i hi', hdec3 j hj']; rfl
 · have hno : embOfSub2 {t.1, t.2.1} = none := by
     unfold embOfSub2; split_ifs with h
     · exfalso; obtain ⟨u, v, huv', hS, hiff⟩ := h
       have hpair : (u = t.1 ∧ v = t.2.1) ∨ (u = t.2.1 ∧ v = t.1) := by
         have hu : u ∈ ({t.1, t.2.1} : Finset (Fin 8)) := hS ▸ mem_insert_self u {v}
         have hv : v ∈ ({t.1, t.2.1} : Finset (Fin 8)) := hS ▸ mem_insert_of_mem (mem_singleton_self v)
         simp only [mem_insert, mem_singleton] at hu hv
         rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
         · exact absurd rfl huv'
         · exact Or.inl ⟨rfl, rfl⟩
         · exact Or.inr ⟨rfl, rfl⟩
         · exact absurd rfl huv'
       have hiff' : G.Adj t.1 t.2.1 ↔ σ.Adj 0 1 := by
         rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
         · exact hiff
         · rwa [G.adj_comm] at hiff
       rw [graphOfNat_adj_iff hsym, graphOfNat_adj_iff hsymσ] at hiff'
       simp only [Fin.val_zero, Fin.val_one] at hiff'
       exact hadj (Bool.eq_iff_iff.2 hiff')
     · rfl
   simp only [hno, bne_iff_ne, ne_eq, hadj, not_false_eq_true, ↓reduceIte]
private def mask4C (g e0 e1 e2 e3 u : Nat) : Nat :=
 (if adj8 g u e0 then 1 else 0) + (if adj8 g u e1 then 2 else 0) +
 (if adj8 g u e2 then 4 else 0) + (if adj8 g u e3 then 8 else 0)
private lemma mask4C_lt (g e0 e1 e2 e3 u : Nat) : mask4C g e0 e1 e2 e3 u < 16 := by
 unfold mask4C; split_ifs <;> omega
private def mask4F (g e0 e1 e2 e3 u : Nat) : Nat :=
 Nat.add (bit8 g u e0) (Nat.add (Nat.mul 2 (bit8 g u e1)) (Nat.add (Nat.mul 4 (bit8 g u e2)) (Nat.mul 8 (bit8 g u e3))))
private lemma mask4F_eq (g e0 e1 e2 e3 u : Nat) : mask4F g e0 e1 e2 e3 u = mask4C g e0 e1 e2 e3 u := by
 unfold mask4F mask4C; simp only [bit8_eq]
 cases adj8 g u e0 <;> cases adj8 g u e1 <;> cases adj8 g u e2 <;> cases adj8 g u e3 <;> rfl
private def fk4FromMasks (ed m0 m1 : Nat) : Nat :=
 ed * 256 + (if m0 ≤ m1 then m0 * 16 + m1 else m1 * 16 + m0)
private def fk4F (ed m0 m1 : Nat) : Nat :=
 Nat.add (Nat.mul ed 256) (cond (Nat.ble m0 m1) (Nat.add (Nat.mul m0 16) m1) (Nat.add (Nat.mul m1 16) m0))
private lemma fk4F_eq (ed m0 m1 : Nat) : fk4F ed m0 m1 = fk4FromMasks ed m0 m1 := by
 unfold fk4F fk4FromMasks
 cases hb : Nat.ble m0 m1
 · have : ¬ m0 ≤ m1 := fun h => by rw [Nat.ble_eq_true_of_le h] at hb; cases hb
   rw [if_neg this]; rfl
 · rw [if_pos (Nat.le_of_ble_eq_true hb)]; rfl
private lemma fk4N_pair_eq_C {g : Nat} (hsym : isSymLoopless 8 g = true) (r : Fin 4 ↪ Fin 8)
   {u v : Fin 8} (huv : u ≠ v) :
   fk4N (graphOfNat 8 g) r {u, v} =
     fk4FromMasks (if adj8 g u.val v.val then 1 else 0)
       (mask4C g (r 0).val (r 1).val (r 2).val (r 3).val u.val)
       (mask4C g (r 0).val (r 1).val (r 2).val (r 3).val v.val) := by
 rw [fk4N_pair_eq (graphOfNat 8 g) r huv]
 have hG := fun x y : Fin 8 => graphOfNat_adj_iff hsym x y
 have hm : ∀ w : Fin 8, (∑ i : Fin 4, if (graphOfNat 8 g).Adj w (r i) then 2 ^ i.val else 0) =
     mask4C g (r 0).val (r 1).val (r 2).val (r 3).val w.val := fun w => by
   rw [Fin.sum_univ_four]; unfold mask4C; simp only [hG]; rfl
 rw [hm u, hm v, hG u v]
 unfold fk4FromMasks
 by_cases hle : mask4C g (r 0).val (r 1).val (r 2).val (r 3).val u.val ≤
     mask4C g (r 0).val (r 1).val (r 2).val (r 3).val v.val
 · simp only [hle, ↓reduceIte, min_eq_left hle, max_eq_right hle]; split_ifs <;> ring
 · have hle' : mask4C g (r 0).val (r 1).val (r 2).val (r 3).val v.val ≤
       mask4C g (r 0).val (r 1).val (r 2).val (r 3).val u.val := le_of_not_ge hle
   simp only [hle, ↓reduceIte, min_eq_right hle', max_eq_left hle']; split_ifs <;> ring
private lemma actKey4Code_fk4FromMasks (c ed m0 m1 : Nat) (hed : ed < 2) (hm0 : m0 < 16) (hm1 : m1 < 16) :
   actKey4Code c (fk4FromMasks ed m0 m1) = fk4FromMasks ed (permMask4Code c m0) (permMask4Code c m1) := by
 unfold actKey4Code fk4FromMasks
 by_cases hle : m0 ≤ m1
 · simp only [hle, ↓reduceIte]
   have h1 : (ed * 256 + (m0 * 16 + m1)) / 256 = ed := by omega
   have h2 : (ed * 256 + (m0 * 16 + m1)) / 16 % 16 = m0 := by omega
   have h3 : (ed * 256 + (m0 * 16 + m1)) % 16 = m1 := by omega
   rw [h1, h2, h3]; split_ifs <;> omega
 · simp only [hle, ↓reduceIte]
   have h1 : (ed * 256 + (m1 * 16 + m0)) / 256 = ed := by omega
   have h2 : (ed * 256 + (m1 * 16 + m0)) / 16 % 16 = m1 := by omega
   have h3 : (ed * 256 + (m1 * 16 + m0)) % 16 = m0 := by omega
   rw [h1, h2, h3]; split_ifs <;> omega
private def decCol (mask : Nat) (mn : Int) (vfCol : Nat → Nat) (k f : Nat) : Int :=
 ((vfCol f / mask ^ k) % mask : Int) + mn
private def score6Vec (u0 u1 u2 u3 u4 u5 : Int) : Int :=
 let s := u0 + u1 + u2 + u3 + u4 + u5
 72 * s * s - 64 * (u0 * u0 + u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4 + u5 * u5) +
   2304 * (u0 * u5 + u1 * u4 + u2 * u3)
private lemma score6Vec_eq_sum (u : Finset (Fin 4) → Int) :
   (∑ p ∈ (univ : Finset (Fin 4)).powersetCard 2 ×ˢ (univ : Finset (Fin 4)).powersetCard 2,
     wCoeff 2 (p.1 ∩ p.2).card * (u p.1 * u p.2)) =
   score6Vec (u {0, 1}) (u {0, 2}) (u {0, 3}) (u {1, 2}) (u {1, 3}) (u {2, 3}) := by
 have hp4 := pair4Data_ok
 rw [Finset.sum_product]
 have h1 : ∀ g : Finset (Fin 4) → ℤ,
     (∑ A ∈ (univ : Finset (Fin 4)).powersetCard 2, g A) =
     g {0, 1} + g {0, 2} + g {0, 3} + g {1, 2} + g {1, 3} + g {2, 3} := fun g => by
   rw [sum_powersetCard_eq_list pair4Data (fun p => ({p.1, p.2} : Finset (Fin 4))) _ g hp4.1 hp4.2.1]
   simp only [pair4Data, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; ring
 rw [h1]; simp_rw [h1]
 have hc00 : wCoeff 2 (({0, 1} : Finset (Fin 4)) ∩ {0, 1}).card = 8 := by decide
 have hc01 : wCoeff 2 (({0, 1} : Finset (Fin 4)) ∩ {0, 2}).card = 72 := by decide
 have hc02 : wCoeff 2 (({0, 1} : Finset (Fin 4)) ∩ {0, 3}).card = 72 := by decide
 have hc03 : wCoeff 2 (({0, 1} : Finset (Fin 4)) ∩ {1, 2}).card = 72 := by decide
 have hc04 : wCoeff 2 (({0, 1} : Finset (Fin 4)) ∩ {1, 3}).card = 72 := by decide
 have hc05 : wCoeff 2 (({0, 1} : Finset (Fin 4)) ∩ {2, 3}).card = 1224 := by decide
 have hc11 : wCoeff 2 (({0, 2} : Finset (Fin 4)) ∩ {0, 2}).card = 8 := by decide
 have hc12 : wCoeff 2 (({0, 2} : Finset (Fin 4)) ∩ {0, 3}).card = 72 := by decide
 have hc13 : wCoeff 2 (({0, 2} : Finset (Fin 4)) ∩ {1, 2}).card = 72 := by decide
 have hc14 : wCoeff 2 (({0, 2} : Finset (Fin 4)) ∩ {1, 3}).card = 1224 := by decide
 have hc15 : wCoeff 2 (({0, 2} : Finset (Fin 4)) ∩ {2, 3}).card = 72 := by decide
 have hc22 : wCoeff 2 (({0, 3} : Finset (Fin 4)) ∩ {0, 3}).card = 8 := by decide
 have hc23 : wCoeff 2 (({0, 3} : Finset (Fin 4)) ∩ {1, 2}).card = 1224 := by decide
 have hc24 : wCoeff 2 (({0, 3} : Finset (Fin 4)) ∩ {1, 3}).card = 72 := by decide
 have hc25 : wCoeff 2 (({0, 3} : Finset (Fin 4)) ∩ {2, 3}).card = 72 := by decide
 have hc33 : wCoeff 2 (({1, 2} : Finset (Fin 4)) ∩ {1, 2}).card = 8 := by decide
 have hc34 : wCoeff 2 (({1, 2} : Finset (Fin 4)) ∩ {1, 3}).card = 72 := by decide
 have hc35 : wCoeff 2 (({1, 2} : Finset (Fin 4)) ∩ {2, 3}).card = 72 := by decide
 have hc44 : wCoeff 2 (({1, 3} : Finset (Fin 4)) ∩ {1, 3}).card = 8 := by decide
 have hc45 : wCoeff 2 (({1, 3} : Finset (Fin 4)) ∩ {2, 3}).card = 72 := by decide
 have hc55 : wCoeff 2 (({2, 3} : Finset (Fin 4)) ∩ {2, 3}).card = 8 := by decide
 have hc10 : wCoeff 2 (({0, 2} : Finset (Fin 4)) ∩ {0, 1}).card = 72 := by decide
 have hc20 : wCoeff 2 (({0, 3} : Finset (Fin 4)) ∩ {0, 1}).card = 72 := by decide
 have hc21 : wCoeff 2 (({0, 3} : Finset (Fin 4)) ∩ {0, 2}).card = 72 := by decide
 have hc30 : wCoeff 2 (({1, 2} : Finset (Fin 4)) ∩ {0, 1}).card = 72 := by decide
 have hc31 : wCoeff 2 (({1, 2} : Finset (Fin 4)) ∩ {0, 2}).card = 72 := by decide
 have hc32 : wCoeff 2 (({1, 2} : Finset (Fin 4)) ∩ {0, 3}).card = 1224 := by decide
 have hc40 : wCoeff 2 (({1, 3} : Finset (Fin 4)) ∩ {0, 1}).card = 72 := by decide
 have hc41 : wCoeff 2 (({1, 3} : Finset (Fin 4)) ∩ {0, 2}).card = 1224 := by decide
 have hc42 : wCoeff 2 (({1, 3} : Finset (Fin 4)) ∩ {0, 3}).card = 72 := by decide
 have hc43 : wCoeff 2 (({1, 3} : Finset (Fin 4)) ∩ {1, 2}).card = 72 := by decide
 have hc50 : wCoeff 2 (({2, 3} : Finset (Fin 4)) ∩ {0, 1}).card = 1224 := by decide
 have hc51 : wCoeff 2 (({2, 3} : Finset (Fin 4)) ∩ {0, 2}).card = 72 := by decide
 have hc52 : wCoeff 2 (({2, 3} : Finset (Fin 4)) ∩ {0, 3}).card = 72 := by decide
 have hc53 : wCoeff 2 (({2, 3} : Finset (Fin 4)) ∩ {1, 2}).card = 72 := by decide
 have hc54 : wCoeff 2 (({2, 3} : Finset (Fin 4)) ∩ {1, 3}).card = 72 := by decide
 rw [hc00, hc01, hc02, hc03, hc04, hc05, hc10, hc11, hc12, hc13, hc14, hc15,
     hc20, hc21, hc22, hc23, hc24, hc25, hc30, hc31, hc32, hc33, hc34, hc35,
     hc40, hc41, hc42, hc43, hc44, hc45, hc50, hc51, hc52, hc53, hc54, hc55]
 unfold score6Vec; ring
private def packF (mask B : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
 | 0, _, _, acc => acc
 | n + 1, w, pw, acc =>
   evalNat (acc + w % mask * pw) fun acc' => evalNat (w / mask) fun w' => evalNat (pw * B) fun pw' =>
     packF mask B n w' pw' acc'
private lemma packF_eq (mask B w : ℕ) : ∀ n j acc,
   packF mask B n (w / mask ^ j) (B ^ j) acc =
     acc + ∑ k ∈ Finset.range n, w / mask ^ (j + k) % mask * B ^ (j + k)
 | 0, _, _ => by simp [packF]
 | n + 1, j, acc => by
   unfold packF
   simp only [evalNat_eq]
   rw [Nat.div_div_eq_div_mul, ← pow_succ, ← pow_succ, packF_eq mask B w n (j + 1),
     Finset.sum_range_succ', Nat.add_zero]
   have h : ∀ k, j + 1 + k = j + (k + 1) := fun k => by omega
   simp only [h]; ring
private def packR (mask B : ℕ) : ℕ → ℕ → ℕ → ℕ
 | 0, _, acc => acc
 | n + 1, w, acc =>
   evalNat (acc * B + w % mask) fun acc' => evalNat (w / mask) fun w' => packR mask B n w' acc'
private lemma packR_eq (mask B w : ℕ) : ∀ n j acc,
   packR mask B n (w / mask ^ j) acc = acc * B ^ n + YR B (fun k => w / mask ^ (j + k) % mask) n
 | 0, _, _ => by simp [packR, YR]
 | n + 1, j, acc => by
   unfold packR
   simp only [evalNat_eq]
   rw [Nat.div_div_eq_div_mul, ← pow_succ, packR_eq mask B w n (j + 1), YR_shift, Nat.add_zero]
   have h : ∀ k, j + 1 + k = j + (k + 1) := fun k => by omega
   simp only [h]; ring
private def score6Cols (mask : Nat) (mn : Int) (nvec w0 w1 w2 w3 w4 w5 : Nat) (acc : Int) : Int :=
 evalNat (36 * nvec * (mask * mask) + 1) fun B => evalNat (B ^ nvec) fun Bn =>
 evalNat (packF mask B nvec w0 1 0) fun f0 => evalNat (packF mask B nvec w1 1 0) fun f1 =>
 evalNat (packF mask B nvec w2 1 0) fun f2 => evalNat (packF mask B nvec w3 1 0) fun f3 =>
 evalNat (packF mask B nvec w4 1 0) fun f4 => evalNat (packF mask B nvec w5 1 0) fun f5 =>
 evalNat (packR mask B nvec w0 0) fun r0 => evalNat (packR mask B nvec w1 0) fun r1 =>
 evalNat (packR mask B nvec w2 0) fun r2 => evalNat (packR mask B nvec w3 0) fun r3 =>
 evalNat (packR mask B nvec w4 0) fun r4 => evalNat (packR mask B nvec w5 0) fun r5 =>
 evalNat (f0 + f1 + f2 + f3 + f4 + f5) fun fs => evalNat (r0 + r1 + r2 + r3 + r4 + r5) fun rs =>
 evalNat (ipC B Bn fs rs) fun A =>
 evalNat (ipC B Bn (f0 + f5) (r0 + r5) + ipC B Bn (f1 + f4) (r1 + r4) + ipC B Bn (f2 + f3) (r2 + r3)) fun P =>
 evalNat (ipC B Bn f0 r0 + ipC B Bn f1 r1 + ipC B Bn f2 r2 + ipC B Bn f3 r3 + ipC B Bn f4 r4 +
   ipC B Bn f5 r5) fun N =>
 evalNat (ipC B Bn fs (GS B nvec)) fun L =>
 acc + (((72 * A + 1152 * P : ℕ) : ℤ) - ((1216 * N : ℕ) : ℤ) + 3040 * mn * ((L : ℕ) : ℤ) +
   9120 * (nvec : ℤ) * (mn * mn))
private lemma score6_sum (mn : ℤ) (a0 a1 a2 a3 a4 a5 : ℕ → ℕ) : ∀ n : ℕ,
   (∑ k ∈ Finset.range n, score6Vec ((a0 k : ℤ) + mn) ((a1 k : ℤ) + mn) ((a2 k : ℤ) + mn)
     ((a3 k : ℤ) + mn) ((a4 k : ℤ) + mn) ((a5 k : ℤ) + mn)) =
   (((72 * (∑ k ∈ Finset.range n, (a0 k + a1 k + a2 k + a3 k + a4 k + a5 k) *
         (a0 k + a1 k + a2 k + a3 k + a4 k + a5 k)) +
       1152 * ((∑ k ∈ Finset.range n, (a0 k + a5 k) * (a0 k + a5 k)) +
         (∑ k ∈ Finset.range n, (a1 k + a4 k) * (a1 k + a4 k)) +
         (∑ k ∈ Finset.range n, (a2 k + a3 k) * (a2 k + a3 k))) : ℕ) : ℤ) -
     ((1216 * ((∑ k ∈ Finset.range n, a0 k * a0 k) + (∑ k ∈ Finset.range n, a1 k * a1 k) +
       (∑ k ∈ Finset.range n, a2 k * a2 k) + (∑ k ∈ Finset.range n, a3 k * a3 k) +
       (∑ k ∈ Finset.range n, a4 k * a4 k) + (∑ k ∈ Finset.range n, a5 k * a5 k)) : ℕ) : ℤ) +
     3040 * mn * ((∑ k ∈ Finset.range n, (a0 k + a1 k + a2 k + a3 k + a4 k + a5 k) * 1 : ℕ) : ℤ) +
     9120 * (n : ℤ) * (mn * mn))
 | 0 => by simp
 | n + 1 => by
   simp only [Finset.sum_range_succ]
   rw [score6_sum mn a0 a1 a2 a3 a4 a5 n]
   unfold score6Vec; push_cast; ring
private lemma score6Cols_eq (mask : Nat) (hmask : 0 < mask) (mn : Int) (vfCol : Nat → Nat)
   (nvec f0 f1 f2 f3 f4 f5 : Nat) :
   score6Cols mask mn nvec (vfCol f0) (vfCol f1) (vfCol f2) (vfCol f3) (vfCol f4) (vfCol f5) 0 =
   ∑ k : Fin nvec, score6Vec
     (decCol mask mn vfCol k.val f0) (decCol mask mn vfCol k.val f1)
     (decCol mask mn vfCol k.val f2) (decCol mask mn vfCol k.val f3)
     (decCol mask mn vfCol k.val f4) (decCol mask mn vfCol k.val f5) := by
 obtain ⟨a, ha⟩ : ∃ a : ℕ → ℕ → ℕ, a = fun f k => vfCol f / mask ^ k % mask := ⟨_, rfl⟩
 obtain ⟨B, hBdef⟩ : ∃ B : ℕ, B = 36 * nvec * (mask * mask) + 1 := ⟨_, rfl⟩
 have hdec : ∀ k f, decCol mask mn vfCol k f = ((a f k : ℕ) : ℤ) + mn := fun k f => by
   simp only [decCol, ha]; push_cast; rfl
 have hle : ∀ f k, a f k ≤ 6 * mask := fun f k => by
   have := Nat.mod_lt (vfCol f / mask ^ k) hmask; simp only [ha]; omega
 have hF : ∀ f, packF mask B nvec (vfCol f) 1 0 = XF B (a f) nvec := fun f => by
   have h := packF_eq mask B (vfCol f) nvec 0 0
   simp only [pow_zero, Nat.div_one, zero_add] at h
   rw [h, ha]; rfl
 have hR : ∀ f, packR mask B nvec (vfCol f) 0 = YR B (a f) nvec := fun f => by
   have h := packR_eq mask B (vfCol f) nvec 0 0
   simp only [pow_zero, Nat.div_one, zero_add, zero_mul] at h
   rw [h, ha]
 have hB6 : nvec * (6 * mask * (6 * mask)) < B := by
   rw [hBdef]; exact Nat.lt_succ_of_le (le_of_eq (by ring))
 have hip : ∀ x y : ℕ → ℕ, (∀ k, x k ≤ 6 * mask) → (∀ k, y k ≤ 6 * mask) →
     ipC B (B ^ nvec) (XF B x nvec) (YR B y nvec) = ∑ k ∈ Finset.range nvec, x k * y k :=
   fun x y hx hy => ip_eq B (6 * mask) nvec x y (fun k _ => hx k) (fun k _ => hy k) hB6
 have h1 : ∀ f k, a f k ≤ mask := fun f k => by
   have := Nat.mod_lt (vfCol f / mask ^ k) hmask; simp only [ha]; omega
 unfold score6Cols
 simp only [evalNat_eq, ← hBdef, hF, hR, GS_eq_YR]
 rw [XF_add B (a f0) (a f1), XF_add B _ (a f2), XF_add B _ (a f3), XF_add B _ (a f4), XF_add B _ (a f5),
   YR_add B (a f0) (a f1), YR_add B _ (a f2), YR_add B _ (a f3), YR_add B _ (a f4), YR_add B _ (a f5),
   XF_add B (a f0) (a f5), XF_add B (a f1) (a f4), XF_add B (a f2) (a f3),
   YR_add B (a f0) (a f5), YR_add B (a f1) (a f4), YR_add B (a f2) (a f3)]
 rw [hip _ _ (fun k => by have := h1 f0 k; have := h1 f1 k; have := h1 f2 k; have := h1 f3 k; have := h1 f4 k; have := h1 f5 k; omega)
     (fun k => by have := h1 f0 k; have := h1 f1 k; have := h1 f2 k; have := h1 f3 k; have := h1 f4 k; have := h1 f5 k; omega),
   hip _ _ (fun k => by have := h1 f0 k; have := h1 f5 k; omega) (fun k => by have := h1 f0 k; have := h1 f5 k; omega),
   hip _ _ (fun k => by have := h1 f1 k; have := h1 f4 k; omega) (fun k => by have := h1 f1 k; have := h1 f4 k; omega),
   hip _ _ (fun k => by have := h1 f2 k; have := h1 f3 k; omega) (fun k => by have := h1 f2 k; have := h1 f3 k; omega),
   hip _ _ (hle f0) (hle f0), hip _ _ (hle f1) (hle f1), hip _ _ (hle f2) (hle f2),
   hip _ _ (hle f3) (hle f3), hip _ _ (hle f4) (hle f4), hip _ _ (hle f5) (hle f5),
   hip _ _ (fun k => by have := h1 f0 k; have := h1 f1 k; have := h1 f2 k; have := h1 f3 k; have := h1 f4 k; have := h1 f5 k; omega)
     (fun _ => by omega)]
 rw [Fin.sum_univ_eq_sum_range (fun k => score6Vec
     (decCol mask mn vfCol k f0) (decCol mask mn vfCol k f1) (decCol mask mn vfCol k f2)
     (decCol mask mn vfCol k f3) (decCol mask mn vfCol k f4) (decCol mask mn vfCol k f5)) nvec]
 simp only [hdec]
 rw [score6_sum mn (a f0) (a f1) (a f2) (a f3) (a f4) (a f5) nvec, zero_add]
private def get4 (r0 r1 r2 r3 : Fin 8) (i : Fin 4) : Fin 8 :=
 match i.val with | 0 => r0 | 1 => r1 | 2 => r2 | _ => r3
private lemma get4_inj {r0 r1 r2 r3 : Fin 8}
   (hnd : ([r0.val, r1.val, r2.val, r3.val] : List Nat).Nodup) :
   Function.Injective (get4 r0 r1 r2 r3) := by
 simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hnd
 intro i j hij
 fin_cases i <;> fin_cases j <;> simp only [get4] at hij <;> try rfl
 all_goals
   exfalso
   exact absurd (congrArg Fin.val hij) (by tauto)
private def ipF (B Bn X Y : Nat) : Nat := Nat.mod (Nat.div (Nat.mul B (Nat.mul X Y)) Bn) B
private lemma ipF_eq (B Bn X Y : Nat) : ipF B Bn X Y = ipC B Bn X Y := rfl
private def score6F (mask : Nat) (mn : Int) (nvec w0 w1 w2 w3 w4 w5 : Nat) (acc : Int) : Int :=
 evalNat (36 * nvec * (mask * mask) + 1) fun B => evalNat (B ^ nvec) fun Bn =>
 evalNat (packF mask B nvec w0 1 0) fun f0 => evalNat (packF mask B nvec w1 1 0) fun f1 =>
 evalNat (packF mask B nvec w2 1 0) fun f2 => evalNat (packF mask B nvec w3 1 0) fun f3 =>
 evalNat (packF mask B nvec w4 1 0) fun f4 => evalNat (packF mask B nvec w5 1 0) fun f5 =>
 evalNat (packR mask B nvec w0 0) fun r0 => evalNat (packR mask B nvec w1 0) fun r1 =>
 evalNat (packR mask B nvec w2 0) fun r2 => evalNat (packR mask B nvec w3 0) fun r3 =>
 evalNat (packR mask B nvec w4 0) fun r4 => evalNat (packR mask B nvec w5 0) fun r5 =>
 evalNat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add f0 f1) f2) f3) f4) f5) fun fs =>
 evalNat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add r0 r1) r2) r3) r4) r5) fun rs =>
 evalNat (ipF B Bn fs rs) fun A =>
 evalNat (Nat.add (Nat.add (ipF B Bn (Nat.add f0 f5) (Nat.add r0 r5)) (ipF B Bn (Nat.add f1 f4) (Nat.add r1 r4)))
   (ipF B Bn (Nat.add f2 f3) (Nat.add r2 r3))) fun P =>
 evalNat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (ipF B Bn f0 r0) (ipF B Bn f1 r1)) (ipF B Bn f2 r2))
   (ipF B Bn f3 r3)) (ipF B Bn f4 r4)) (ipF B Bn f5 r5)) fun N =>
 evalNat (ipF B Bn fs (GS B nvec)) fun L =>
 evalInt (3040 * mn) fun k1 => evalInt (9120 * (nvec : ℤ) * (mn * mn)) fun k2 =>
 Int.add acc (Int.add (Int.subNatNat (Nat.add (Nat.mul 72 A) (Nat.mul 1152 P)) (Nat.mul 1216 N))
   (Int.add (Int.mul k1 (Int.ofNat L)) k2))
private lemma score6F_eq (mask : Nat) (mn : Int) (nvec w0 w1 w2 w3 w4 w5 : Nat) (acc : Int) :
   score6F mask mn nvec w0 w1 w2 w3 w4 w5 acc = score6Cols mask mn nvec w0 w1 w2 w3 w4 w5 acc := by
 unfold score6F score6Cols
 simp only [evalNat_eq, evalInt_eq, ipF_eq, Int.subNatNat_eq_coe, Nat.add_eq, Nat.mul_eq]
 show acc + (((((72 * _ + 1152 * (_ + _ + _) : ℕ) : ℤ)) - ((1216 * (_ + _ + _ + _ + _ + _) : ℕ) : ℤ)) + (3040 * mn * ((_ : ℕ) : ℤ) + _)) = _
 push_cast; ring
private def evalS4AutStep (fk4Tab vfCol : Nat → Nat) (mask nvec : Nat) (mn : Int)
   (e01 e02 e03 e12 e13 e23 m0 m1 m2 m3 c : Nat) : Int :=
 evalNat (pm4 c m0) fun pm0 =>
 evalNat (pm4 c m1) fun pm1 =>
 evalNat (pm4 c m2) fun pm2 =>
 evalNat (pm4 c m3) fun pm3 =>
 evalNat (vfCol (fk4Tab (fk4F e01 pm0 pm1))) fun w0 =>
 evalNat (vfCol (fk4Tab (fk4F e02 pm0 pm2))) fun w1 =>
 evalNat (vfCol (fk4Tab (fk4F e03 pm0 pm3))) fun w2 =>
 evalNat (vfCol (fk4Tab (fk4F e12 pm1 pm2))) fun w3 =>
 evalNat (vfCol (fk4Tab (fk4F e13 pm1 pm3))) fun w4 =>
 evalNat (vfCol (fk4Tab (fk4F e23 pm2 pm3))) fun w5 =>
 score6F mask mn nvec w0 w1 w2 w3 w4 w5 0
private def evalS4Step (σNat fpσ : Nat) (auts : List Nat) (fk4Tab vfCol : Nat → Nat)
   (mask nvec : Nat) (mn : Int) (g : Nat)
   (t : Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8) : Option Int :=
 let (s0, s1, s2, s3, r0, r1, r2, r3) := t
 let S := [s0.val, s1.val, s2.val, s3.val]
 if fp4T (c6 g s0.val s1.val s2.val s3.val) != fpσ then some 0
 else
   match findEmb4 g σNat s0.val s1.val s2.val s3.val with
   | none => none
   | some code =>
     if !checkEmb 4 g σNat code S then none
     else
       evalNat (decPerm code 0) fun e0 => evalNat (decPerm code 1) fun e1 =>
       evalNat (decPerm code 2) fun e2 => evalNat (decPerm code 3) fun e3 =>
       evalNat (mask4F g e0 e1 e2 e3 r0.val) fun m0 =>
       evalNat (mask4F g e0 e1 e2 e3 r1.val) fun m1 =>
       evalNat (mask4F g e0 e1 e2 e3 r2.val) fun m2 =>
       evalNat (mask4F g e0 e1 e2 e3 r3.val) fun m3 =>
       evalNat (bit8 g r0.val r1.val) fun e01 =>
       evalNat (bit8 g r0.val r2.val) fun e02 =>
       evalNat (bit8 g r0.val r3.val) fun e03 =>
       evalNat (bit8 g r1.val r2.val) fun e12 =>
       evalNat (bit8 g r1.val r3.val) fun e13 =>
       evalNat (bit8 g r2.val r3.val) fun e23 =>
       some (foldSumInt (evalS4AutStep fk4Tab vfCol mask nvec mn e01 e02 e03 e12 e13 e23 m0 m1 m2 m3) auts 0)
private def evalS4C (σNat fpσ : Nat) (auts : List Nat) (fk4Tab vfCol : Nat → Nat)
   (mask nvec : Nat) (mn : Int) (g : Nat) : Option Int :=
 foldSumOptInt (evalS4Step σNat fpσ auts fk4Tab vfCol mask nvec mn g) sub4Data 0
private lemma fpGraph_eq_fpSubC4 {R : Nat} (hsymR : isSymLoopless 4 R = true) :
   fpGraph (graphOfNat 4 R) = fpSubC R [0, 1, 2, 3] := by
 unfold fpSubC fpGraph; rw [insSort_eq_mergeSort]
 have huniv : (Finset.univ : Finset (Fin 4)).val = ↑(List.finRange 4) := by ext x; simp [List.count_finRange]
 rw [huniv, Multiset.map_coe, Multiset.coe_sort]
 congr 3
 have hdegR : ∀ i : Fin 4, degInList R [0, 1, 2, 3] i.val = ∑ j : Fin 4, if (graphOfNat 4 R).Adj i j then 1 else 0 := fun i => by
   rw [sum_fin_eq_list_map]; unfold degInList
   simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil, graphOfNat_adj_iff hsymR]; rfl
 have hvcR : ∀ i : Fin 4, vCodeInList R [0, 1, 2, 3] i.val = vCode (graphOfNat 4 R) i := fun i => by
   unfold vCodeInList vCode; rw [hdegR i]; congr 1
   rw [sum_fin_eq_list_map]
   simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil, graphOfNat_adj_iff hsymR]; rfl
 simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil, ← hvcR]; rfl
private lemma evalS4AutStep_eq {g code c mask nvec : Nat} (mn : Int) (hmask : 0 < mask)
   (hsym : isSymLoopless 8 g = true) (hpc : isPermPack 4 c = true)
   (rC : Fin 4 ↪ Fin 8) (hrC_val : ∀ i : Fin 4, (rC i).val = decPerm code i.val)
   {r0 r1 r2 r3 : Fin 8} (hnd : ([r0.val, r1.val, r2.val, r3.val] : List Nat).Nodup)
   (hcompl : (Finset.univ.image rC)ᶜ = {r0, r1, r2, r3})
   (fk4Tab vfCol : Nat → Nat) :
   let G := graphOfNat 8 g
   let r := (permOfCode (s := 4) c).toEmbedding.trans rC
   (∑ k : Fin nvec,
     ∑ p ∈ (univ.image r)ᶜ.powersetCard 2 ×ˢ (univ.image r)ᶜ.powersetCard 2,
       wCoeff 2 (p.1 ∩ p.2).card *
         (decCol mask mn vfCol k.val (fk4Tab (fk4N G r p.1)) *
          decCol mask mn vfCol k.val (fk4Tab (fk4N G r p.2)))) =
   evalS4AutStep fk4Tab vfCol mask nvec mn
     (if adj8 g r0.val r1.val then 1 else 0) (if adj8 g r0.val r2.val then 1 else 0)
     (if adj8 g r0.val r3.val then 1 else 0) (if adj8 g r1.val r2.val then 1 else 0)
     (if adj8 g r1.val r3.val then 1 else 0) (if adj8 g r2.val r3.val then 1 else 0)
     (mask4C g (decPerm code 0) (decPerm code 1) (decPerm code 2) (decPerm code 3) r0.val)
     (mask4C g (decPerm code 0) (decPerm code 1) (decPerm code 2) (decPerm code 3) r1.val)
     (mask4C g (decPerm code 0) (decPerm code 1) (decPerm code 2) (decPerm code 3) r2.val)
     (mask4C g (decPerm code 0) (decPerm code 1) (decPerm code 2) (decPerm code 3) r3.val) c := by
 intro G r
 let rem : Fin 4 ↪ Fin 8 := ⟨get4 r0 r1 r2 r3, get4_inj hnd⟩
 have hrem_img : Finset.univ.image rem = (Finset.univ.image r)ᶜ := by
   have himg : Finset.univ.image r = Finset.univ.image rC := by
     ext x; simp only [mem_image, mem_univ, true_and, r, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
     exact ⟨fun ⟨i, hi⟩ => ⟨permOfCode c i, hi⟩, fun ⟨j, hj⟩ => ⟨(permOfCode c).symm j, by simpa using hj⟩⟩
   rw [himg, hcompl]; ext x; simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
   constructor
   · rintro ⟨i, rfl⟩; fin_cases i <;> simp [rem, get4]
   · rintro (rfl | rfl | rfl | rfl) <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
 have hcard_int : ∀ A B : Finset (Fin 4), (A.image rem ∩ B.image rem).card = (A ∩ B).card := fun A B => by
   rw [← Finset.image_inter _ _ rem.injective, card_image_of_injective _ rem.injective]
 have hpair_fk : ∀ i j : Fin 4, i ≠ j →
     fk4N G r (({i, j} : Finset (Fin 4)).image rem) =
       fk4FromMasks (if adj8 g (rem i).val (rem j).val then 1 else 0)
         (permMask4Code c (mask4C g (decPerm code 0) (decPerm code 1) (decPerm code 2) (decPerm code 3) (rem i).val))
         (permMask4Code c (mask4C g (decPerm code 0) (decPerm code 1) (decPerm code 2) (decPerm code 3) (rem j).val)) := by
   intro i j hij
   have himg2 : ({i, j} : Finset (Fin 4)).image rem = {rem i, rem j} := by
     simp [Finset.image_insert, Finset.image_singleton]
   have hne : rem i ≠ rem j := fun h => hij (rem.injective h)
   rw [himg2, fk4N_aut G rC (permOfCode c) (Finset.card_pair hne), ← actKey4Code_eq hpc,
       fk4N_pair_eq_C hsym rC hne, hrC_val 0, hrC_val 1, hrC_val 2, hrC_val 3]
   exact actKey4Code_fk4FromMasks c _ _ _ (by split_ifs <;> omega) (mask4C_lt ..) (mask4C_lt ..)
 unfold evalS4AutStep; simp only [evalNat_eq, pm4_eq, fk4F_eq, score6F_eq]
 rw [score6Cols_eq mask hmask]
 refine sum_congr rfl fun k _ => ?_
 rw [sum_powersetCard_image rem (Finset.univ.image r) hrem_img
     (fun A B => wCoeff 2 (A ∩ B).card * (decCol mask mn vfCol k.val (fk4Tab (fk4N G r A)) * decCol mask mn vfCol k.val (fk4Tab (fk4N G r B))))]
 simp_rw [hcard_int]
 rw [score6Vec_eq_sum (fun A => decCol mask mn vfCol k.val (fk4Tab (fk4N G r (A.image rem))))]
 rw [hpair_fk 0 1 (by decide), hpair_fk 0 2 (by decide), hpair_fk 0 3 (by decide),
     hpair_fk 1 2 (by decide), hpair_fk 1 3 (by decide), hpair_fk 2 3 (by decide)]
 rfl
private lemma sos8_s4_eval_eq (σNat mask nvec : Nat) (mn : Int) (hmask : 0 < mask)
   (hsymσ : isSymLoopless 4 σNat = true) (auts : List Nat) (h_aut : autListOk 4 σNat auts = true)
   (fk4Tab vfCol : Nat → Nat) {g : Nat} (hsym : isSymLoopless 8 g = true) {score : Int}
   (heval : evalS4C σNat (fpSubC σNat [0, 1, 2, 3]) auts fk4Tab vfCol mask nvec mn g = some score) :
   (∑ k : Fin nvec, ∑ π : Equiv.Perm (Fin 8),
     F_sos8 (s := 4) (d := 2) rfl (graphOfNat 4 σNat)
       (fun G S => decCol mask mn vfCol k.val (fk4Tab (fk4N G (Fin.castLEEmb (by decide)) S)))
       ((graphOfNat 8 g).comap π)) = score := by
 set G := graphOfNat 8 g
 set σ := graphOfNat 4 σNat
 have hstep : ∀ k : Fin nvec,
     (∑ π : Equiv.Perm (Fin 8), F_sos8 (s := 4) (d := 2) rfl σ
       (fun G' S => decCol mask mn vfCol k.val (fk4Tab (fk4N G' (Fin.castLEEmb (by decide)) S))) (G.comap π)) =
     ∑ r ∈ (univ : Finset (Fin 4 ↪ Fin 8)).filter (fun r => ∀ i j : Fin 4, G.Adj (r i) (r j) ↔ σ.Adj i j),
       ∑ p ∈ (univ.image r)ᶜ.powersetCard 2 ×ˢ (univ.image r)ᶜ.powersetCard 2,
         wCoeff 2 (p.1 ∩ p.2).card *
           (decCol mask mn vfCol k.val (fk4Tab (fk4N G r p.1)) * decCol mask mn vfCol k.val (fk4Tab (fk4N G r p.2))) := fun k =>
   symm_sos8_eq (s := 4) (d := 2) rfl G σ
     (fun G' S => decCol mask mn vfCol k.val (fk4Tab (fk4N G' (Fin.castLEEmb (by decide)) S)))
     (fun r S => decCol mask mn vfCol k.val (fk4Tab (fk4N G r S)))
     (fun g' S _ => by rw [fk4N_comap])
 simp_rw [hstep]
 rw [Finset.sum_comm]
 let embOfSub4 : Finset (Fin 8) → Option (Fin 4 ↪ Fin 8) := fun S =>
   if h : ∃ r : Fin 4 ↪ Fin 8, Finset.univ.image r = S ∧ ∀ i j : Fin 4, G.Adj (r i) (r j) ↔ σ.Adj i j
   then some h.choose else none
 have h_some4 : ∀ S ∈ (univ : Finset (Fin 8)).powersetCard 4, ∀ r0 : Fin 4 ↪ Fin 8,
     embOfSub4 S = some r0 → Finset.univ.image r0 = S ∧ ∀ i j : Fin 4, G.Adj (r0 i) (r0 j) ↔ σ.Adj i j := by
   intro S _ r0 hr0
   by_cases h : ∃ r : Fin 4 ↪ Fin 8, Finset.univ.image r = S ∧ ∀ i j : Fin 4, G.Adj (r i) (r j) ↔ σ.Adj i j
   · simp only [embOfSub4, h, ↓reduceDIte, Option.some.injEq] at hr0; subst hr0; exact h.choose_spec
   · simp [embOfSub4, h] at hr0
 have h_none4 : ∀ S ∈ (univ : Finset (Fin 8)).powersetCard 4, embOfSub4 S = none →
     ¬ ∃ r : Fin 4 ↪ Fin 8, Finset.univ.image r = S ∧ ∀ i j : Fin 4, G.Adj (r i) (r j) ↔ σ.Adj i j := by
   intro S _ hno h; unfold embOfSub4 at hno; simp [h] at hno
 rw [sum_emb_by_subset_aut G σ _ embOfSub4 h_some4 h_none4]
 have hsub4 := sub4Data_ok
 rw [sum_powersetCard_eq_list sub4Data (fun t => ({t.1, t.2.1, t.2.2.1, t.2.2.2.1} : Finset (Fin 8))) _ _ hsub4.1 hsub4.2.1]
 rw [← zero_add (List.map _ sub4Data).sum]
 refine foldSumOptInt_sound (evalS4Step σNat (fpSubC σNat [0, 1, 2, 3]) auts fk4Tab vfCol mask nvec mn g) _ sub4Data 0 score ?_ heval
 · intro t ht val hval
   have hok_t := List.all_eq_true.1 hsub4.2.2 t ht
   simp only [Bool.and_eq_true, beq_iff_eq] at hok_t
   obtain ⟨hcompl_t, hnd_t⟩ := hok_t
   have hnd8 : ([t.1.val, t.2.1.val, t.2.2.1.val, t.2.2.2.1.val, t.2.2.2.2.1.val, t.2.2.2.2.2.1.val,
       t.2.2.2.2.2.2.1.val, t.2.2.2.2.2.2.2.val] : List Nat).Nodup := of_decide_eq_true hnd_t
   have hnd4 : ([t.1.val, t.2.1.val, t.2.2.1.val, t.2.2.2.1.val] : List Nat).Nodup := by
     simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hnd8 ⊢
     exact ⟨⟨hnd8.1.1, hnd8.1.2.1, hnd8.1.2.2.1⟩, ⟨hnd8.2.1.1, hnd8.2.1.2.1⟩, hnd8.2.2.1.1⟩
   unfold evalS4Step at hval; dsimp only at hval
   rw [fp4_eq hsym (Fin.isLt _) (Fin.isLt _) (Fin.isLt _) (Fin.isLt _)] at hval
   by_cases hfp : fpSubC g [t.1.val, t.2.1.val, t.2.2.1.val, t.2.2.2.1.val] = fpSubC σNat [0, 1, 2, 3]
   · simp only [bne_iff_ne, ne_eq, hfp, not_true_eq_false, ↓reduceIte] at hval
     cases hfe : findEmb4 g σNat t.1.val t.2.1.val t.2.2.1.val t.2.2.2.1.val with
     | none => simp [hfe] at hval
     | some code =>
       simp only [hfe] at hval
       by_cases hchk : checkEmb 4 g σNat code [t.1.val, t.2.1.val, t.2.2.1.val, t.2.2.2.1.val] = true
       · simp only [hchk, Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalNat_eq, mask4F_eq, bit8_ite, Option.some.injEq] at hval
         have hlt4 : ∀ x ∈ [t.1.val, t.2.1.val, t.2.2.1.val, t.2.2.2.1.val], x < 8 := by
           intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
           rcases hx with rfl | rfl | rfl | rfl <;> exact Fin.isLt _
         obtain ⟨rC, hrC_val, hrC_img, hrC_adj⟩ := checkEmb_sound hsym hsymσ rfl hnd4 hlt4 hchk
         have hrC_img' : Finset.univ.image rC = {t.1, t.2.1, t.2.2.1, t.2.2.2.1} := by
           rw [hrC_img]; ext x; simp [Fin.ext_iff]
         have hex_r : ∃ r : Fin 4 ↪ Fin 8, Finset.univ.image r = {t.1, t.2.1, t.2.2.1, t.2.2.2.1} ∧
             ∀ i j : Fin 4, G.Adj (r i) (r j) ↔ σ.Adj i j := ⟨rC, hrC_img', hrC_adj⟩
         have hsome_r : ∃ r0, embOfSub4 {t.1, t.2.1, t.2.2.1, t.2.2.2.1} = some r0 := by
           unfold embOfSub4; simp only [hex_r, ↓reduceDIte]; exact ⟨_, rfl⟩
         obtain ⟨r0, hr0⟩ := hsome_r
         obtain ⟨hr0S, hr0Adj⟩ := h_some4 _ (by rw [← hsub4.2.1]; exact List.mem_toFinset.2 (List.mem_map.2 ⟨t, ht, rfl⟩)) r0 hr0
         simp only [hr0]
         have hmem_c : ∀ i : Fin 4, ∃ j : Fin 4, rC j = r0 i := by
           intro i
           have hi : r0 i ∈ Finset.univ.image rC := hrC_img'.symm ▸ hr0S ▸ mem_image_of_mem r0 (mem_univ i)
           rcases mem_image.1 hi with ⟨j, _, hj⟩; exact ⟨j, hj⟩
         let ρ : Equiv.Perm (Fin 4) := Equiv.ofBijective (fun i => (hmem_c i).choose)
           (Finite.injective_iff_bijective.1 fun a b hab =>
             r0.injective ((hmem_c a).choose_spec.symm.trans ((congrArg rC hab).trans (hmem_c b).choose_spec)))
         have hρ_eq : ρ.toEmbedding.trans rC = r0 := by
           apply DFunLike.ext; intro i
           simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, ρ, Equiv.ofBijective_apply]
           exact (hmem_c i).choose_spec
         have hρ_aut : isAut σ ρ := by
           intro i j; rw [← hrC_adj, ← hr0Adj]; simp only [← hρ_eq, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]; rfl
         have hreidx : (∑ τ ∈ (univ : Finset (Equiv.Perm (Fin 4))).filter (isAut σ),
             ∑ k : Fin nvec, ∑ p ∈ (univ.image (τ.toEmbedding.trans r0))ᶜ.powersetCard 2 ×ˢ
                 (univ.image (τ.toEmbedding.trans r0))ᶜ.powersetCard 2,
               wCoeff 2 (p.1 ∩ p.2).card * (decCol mask mn vfCol k.val (fk4Tab (fk4N G (τ.toEmbedding.trans r0) p.1)) *
                 decCol mask mn vfCol k.val (fk4Tab (fk4N G (τ.toEmbedding.trans r0) p.2)))) =
           ∑ τ ∈ (univ : Finset (Equiv.Perm (Fin 4))).filter (isAut σ),
             ∑ k : Fin nvec, ∑ p ∈ (univ.image (τ.toEmbedding.trans rC))ᶜ.powersetCard 2 ×ˢ
                 (univ.image (τ.toEmbedding.trans rC))ᶜ.powersetCard 2,
               wCoeff 2 (p.1 ∩ p.2).card * (decCol mask mn vfCol k.val (fk4Tab (fk4N G (τ.toEmbedding.trans rC) p.1)) *
                 decCol mask mn vfCol k.val (fk4Tab (fk4N G (τ.toEmbedding.trans rC) p.2))) := by
           refine Finset.sum_nbij' (fun τ => ρ * τ) (fun τ => ρ⁻¹ * τ) ?_ ?_ ?_ ?_ ?_
           · intro τ hτ; exact mem_filter.2 ⟨mem_univ _, isAut_mul hρ_aut (mem_filter.1 hτ).2⟩
           · intro τ hτ; exact mem_filter.2 ⟨mem_univ _, isAut_mul (isAut_inv hρ_aut) (mem_filter.1 hτ).2⟩
           · intro τ _; simp
           · intro τ _; simp
           · intro τ _; have hc : (ρ * τ).toEmbedding.trans rC = τ.toEmbedding.trans r0 := by
               ext i; simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.Perm.mul_apply, ← hρ_eq]
             rw [hc]
         rw [hreidx, sum_aut_eq_list (by decide : 4 ≤ 8) hsymσ auts h_aut, ← hval, foldSumInt_eq, zero_add]
         have hnd_rem : ([t.2.2.2.2.1.val, t.2.2.2.2.2.1.val, t.2.2.2.2.2.2.1.val, t.2.2.2.2.2.2.2.val] : List Nat).Nodup :=
           (List.nodup_cons.1 (List.nodup_cons.1 (List.nodup_cons.1 (List.nodup_cons.1 hnd8).2).2).2).2
         exact congrArg List.sum (List.map_congr_left fun c hc => by
           have hpc : isPermPack 4 c = true := by
             have h1 := h_aut; unfold autListOk at h1
             simp only [Bool.and_eq_true, List.all_eq_true] at h1; exact (h1.1.2 c hc).1
           exact evalS4AutStep_eq mn hmask hsym hpc rC hrC_val hnd_rem (hrC_img'.symm ▸ hcompl_t) fk4Tab vfCol)
       · simp [hchk] at hval
   · simp only [bne_iff_ne, ne_eq, hfp, not_false_eq_true, ↓reduceIte, Option.some.injEq] at hval
     subst hval
     let enumS : Fin 4 ↪ Fin 8 := ⟨get4 t.1 t.2.1 t.2.2.1 t.2.2.2.1, get4_inj hnd4⟩
     have henum_img : Finset.univ.image enumS = {t.1, t.2.1, t.2.2.1, t.2.2.2.1} := by
       ext x; simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
       constructor
       · rintro ⟨i, rfl⟩; fin_cases i <;> simp [enumS, get4]
       · rintro (rfl | rfl | rfl | rfl) <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
     have hno : ¬ ∃ r : Fin 4 ↪ Fin 8, Finset.univ.image r = {t.1, t.2.1, t.2.2.1, t.2.2.2.1} ∧
         ∀ i j : Fin 4, G.Adj (r i) (r j) ↔ σ.Adj i j :=
       fpGraph_ne_no_emb G σ _ enumS henum_img (by rw [(fpSubC_eq_fpGraph hsym enumS).symm, fpGraph_eq_fpSubC4 hsymσ]; exact hfp)
     have hemb_none : embOfSub4 {t.1, t.2.1, t.2.2.1, t.2.2.2.1} = none := by unfold embOfSub4; simp [hno]
     simp [hemb_none]
private def dec4 (w i : Nat) : Int := ((w / 2 ^ (4 * i)) % 16 : Int)
private def mask6OfBool (m : Fin 6 → Bool) : Nat :=
 ∑ i : Fin 6, if m i then 2 ^ i.val else 0
private def mask6C (g e0 e1 e2 e3 e4 e5 u : Nat) : Nat :=
 (if adj8 g u e0 then 1 else 0) + (if adj8 g u e1 then 2 else 0) +
 (if adj8 g u e2 then 4 else 0) + (if adj8 g u e3 then 8 else 0) +
 (if adj8 g u e4 then 16 else 0) + (if adj8 g u e5 then 32 else 0)
private def mask6F (g e0 e1 e2 e3 e4 e5 u : Nat) : Nat :=
 Nat.add (bit8 g u e0) (Nat.add (Nat.mul 2 (bit8 g u e1)) (Nat.add (Nat.mul 4 (bit8 g u e2))
   (Nat.add (Nat.mul 8 (bit8 g u e3)) (Nat.add (Nat.mul 16 (bit8 g u e4)) (Nat.mul 32 (bit8 g u e5))))))
private lemma mask6F_eq (g e0 e1 e2 e3 e4 e5 u : Nat) : mask6F g e0 e1 e2 e3 e4 e5 u = mask6C g e0 e1 e2 e3 e4 e5 u := by
 unfold mask6F mask6C; simp only [bit8_eq]
 cases adj8 g u e0 <;> cases adj8 g u e1 <;> cases adj8 g u e2 <;> cases adj8 g u e3 <;> cases adj8 g u e4 <;>
   cases adj8 g u e5 <;> rfl
private def cut6TermC (pPack poutPack : Nat) (rrConst : Int) (ed : Bool) (m0 m1 : Nat) : Int :=
 evalNat m0 fun m0 => evalNat m1 fun m1 =>
 evalInt (dec4 poutPack m0) fun pm0 => evalInt (dec4 poutPack m1) fun pm1 =>
 (if ed then 612 * wPair pm0 pm1 else 0) +
 ((if m0 % 2 == 1 then 36 * wPair (dec4 pPack 0) pm0 else 0) +
  (if (m0 / 2) % 2 == 1 then 36 * wPair (dec4 pPack 1) pm0 else 0) +
  (if (m0 / 4) % 2 == 1 then 36 * wPair (dec4 pPack 2) pm0 else 0) +
  (if (m0 / 8) % 2 == 1 then 36 * wPair (dec4 pPack 3) pm0 else 0) +
  (if (m0 / 16) % 2 == 1 then 36 * wPair (dec4 pPack 4) pm0 else 0) +
  (if (m0 / 32) % 2 == 1 then 36 * wPair (dec4 pPack 5) pm0 else 0)) +
 ((if m1 % 2 == 1 then 36 * wPair (dec4 pPack 0) pm1 else 0) +
  (if (m1 / 2) % 2 == 1 then 36 * wPair (dec4 pPack 1) pm1 else 0) +
  (if (m1 / 4) % 2 == 1 then 36 * wPair (dec4 pPack 2) pm1 else 0) +
  (if (m1 / 8) % 2 == 1 then 36 * wPair (dec4 pPack 3) pm1 else 0) +
  (if (m1 / 16) % 2 == 1 then 36 * wPair (dec4 pPack 4) pm1 else 0) +
  (if (m1 / 32) % 2 == 1 then 36 * wPair (dec4 pPack 5) pm1 else 0)) +
 2 * rrConst - 6144
private def dk (w i : Nat) : Nat := Nat.mod (Nat.shiftRight w (Nat.mul 4 i)) 16
private lemma dk_eq (w i : Nat) : ((dk w i : Nat) : Int) = dec4 w i := by
 unfold dk dec4
 show (((w >>> (4 * i)) % 16 : Nat) : Int) = _
 rw [Nat.shiftRight_eq_div_pow]; push_cast; rfl
private lemma ifb (m k : Nat) (X : Int) : (if (m / 2 ^ k) % 2 == 1 then X else 0) = ((bitAt m k : Nat) : Int) * X := by
 unfold bitAt
 show _ = (((m >>> k) &&& 1 : Nat) : Int) * X
 rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
 rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ k) with h | h <;> simp [h]
private def cA (pP m q k : Nat) : Nat := Nat.mul (bitAt m k) (Nat.add (Nat.mul (Nat.mul 2 (dk pP k)) q) 64)
private def cB (pP m q k : Nat) : Nat := Nat.mul (bitAt m k) (Nat.add (dk pP k) q)
private def s6 (f : Nat → Nat) : Nat := Nat.add (f 0) (Nat.add (f 1) (Nat.add (f 2) (Nat.add (f 3) (Nat.add (f 4) (f 5)))))
private def cut6F (pPack poutPack : Nat) (rrConst : Int) (ed : Bool) (m0 m1 : Nat) : Int :=
 evalNat m0 fun m0 => evalNat m1 fun m1 =>
 evalNat (dk poutPack m0) fun q0 => evalNat (dk poutPack m1) fun q1 =>
 Int.subNatNat
   (Nat.add (cond ed (Nat.mul 612 (Nat.add (Nat.mul (Nat.mul 2 q0) q1) 64)) 0)
     (Nat.mul 36 (Nat.add (s6 (cA pPack m0 q0)) (s6 (cA pPack m1 q1)))))
   (Nat.add (cond ed (Nat.mul 4896 (Nat.add q0 q1)) 0)
     (Nat.add (Nat.mul 288 (Nat.add (s6 (cB pPack m0 q0)) (s6 (cB pPack m1 q1)))) 6144)) + 2 * rrConst
private lemma cut6F_eq (pPack poutPack : Nat) (rrConst : Int) (ed : Bool) (m0 m1 : Nat) :
   cut6F pPack poutPack rrConst ed m0 m1 = cut6TermC pPack poutPack rrConst ed m0 m1 := by
 have e0 : ∀ (m : Nat) (X : Int), (if m % 2 == 1 then X else 0) = ((bitAt m 0 : Nat) : Int) * X :=
   fun m X => by simpa using ifb m 0 X
 have e1 : ∀ (m : Nat) (X : Int), (if (m / 2) % 2 == 1 then X else 0) = ((bitAt m 1 : Nat) : Int) * X :=
   fun m X => by simpa using ifb m 1 X
 have e2 : ∀ (m : Nat) (X : Int), (if (m / 4) % 2 == 1 then X else 0) = ((bitAt m 2 : Nat) : Int) * X :=
   fun m X => by simpa using ifb m 2 X
 have e3 : ∀ (m : Nat) (X : Int), (if (m / 8) % 2 == 1 then X else 0) = ((bitAt m 3 : Nat) : Int) * X :=
   fun m X => by simpa using ifb m 3 X
 have e4 : ∀ (m : Nat) (X : Int), (if (m / 16) % 2 == 1 then X else 0) = ((bitAt m 4 : Nat) : Int) * X :=
   fun m X => by simpa using ifb m 4 X
 have e5 : ∀ (m : Nat) (X : Int), (if (m / 32) % 2 == 1 then X else 0) = ((bitAt m 5 : Nat) : Int) * X :=
   fun m X => by simpa using ifb m 5 X
 unfold cut6F cut6TermC s6 cA cB
 simp only [evalNat_eq, evalInt_eq, e1, e2, e3, e4, e5, ← dk_eq, Int.subNatNat_eq_coe]
 simp only [e0]
 cases ed <;> simp only [cond_true, cond_false, ↓reduceIte, Bool.false_eq_true] <;> unfold wPair <;>
   simp only [Nat.add_eq, Nat.mul_eq] <;> push_cast <;> ring
private def rrConstC (R pPack : Nat) : Int :=
 ((List.range 6).map fun i =>
   ((List.range 6).map fun j => if adj8 R i j then wPair (dec4 pPack i) (dec4 pPack j) else 0).sum).sum
private lemma rrConstC_eq {R : Nat} (hsymR : isSymLoopless 6 R = true) (pPack : Nat) :
   rrConstC R pPack = ∑ i : Fin 6, ∑ j : Fin 6,
     if (graphOfNat 6 R).Adj i j then wPair (dec4 pPack i.val) (dec4 pPack j.val) else 0 := by
 unfold rrConstC
 have h1 : ∀ f : Fin 6 → Int, (∑ i : Fin 6, f i) = ((List.range 6).map fun i => if h : i < 6 then f ⟨i, h⟩ else 0).sum := by
   intro f; rw [Fin.sum_univ_six]; simp [List.range_succ]; ring
 rw [h1]; congr 1
 refine List.ext_getElem (by simp) fun i h1' h2' => ?_
 have hi : i < 6 := by simp at h1'; exact h1'
 simp only [List.getElem_map, List.getElem_range, hi, ↓reduceDIte]
 rw [h1]; congr 1
 refine List.ext_getElem (by simp) fun j h3 h4 => ?_
 have hj : j < 6 := by simp at h3; exact h3
 simp only [List.getElem_map, List.getElem_range, hj, ↓reduceDIte, graphOfNat_adj_iff hsymR]
private def sos6TermGo (vf : Nat → Nat → Int) (m0 m1 : Nat) : Nat → Int → Int
 | 0, acc => acc
 | k' + 1, acc =>
   evalInt (vf k' m0) fun a => evalInt (vf k' m1) fun b =>
   evalInt (acc + a * a + b * b + 34 * a * b) fun acc' => sos6TermGo vf m0 m1 k' acc'
private lemma sos6TermGo_eq (vf : Nat → Nat → Int) (m0 m1 : Nat) :
   ∀ k acc, sos6TermGo vf m0 m1 k acc =
     acc + ∑ i ∈ Finset.range k, (vf i m0 * vf i m0 + vf i m1 * vf i m1 + 34 * vf i m0 * vf i m1) := by
 intro k; induction k with
 | zero => intro acc; simp [sos6TermGo]
 | succ k' ih =>
   intro acc; unfold sos6TermGo
   simp only [evalInt_eq, ih, Finset.sum_range_succ]; ring
private def findFp6 (r6List : List Nat) (r6Fp : Nat → Nat) (fp : Nat) : Option Nat :=
 match r6List with
 | [] => none
 | ri :: rest => if r6Fp ri == fp then some ri else findFp6 rest r6Fp fp
private lemma findFp6_some (r6List : List Nat) (r6Fp : Nat → Nat) (fp ri : Nat)
   (h : findFp6 r6List r6Fp fp = some ri) : ri ∈ r6List ∧ r6Fp ri = fp := by
 induction r6List with
 | nil => simp [findFp6] at h
 | cons r rest ih =>
   unfold findFp6 at h
   by_cases heq : r6Fp r = fp
   · simp only [heq, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
     subst h; exact ⟨List.mem_cons_self .., heq⟩
   · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at h
     obtain ⟨h1, h2⟩ := ih h; exact ⟨List.mem_cons_of_mem _ h1, h2⟩
private lemma findFp6_none (r6List : List Nat) (r6Fp : Nat → Nat) (fp : Nat)
   (h : findFp6 r6List r6Fp fp = none) : ∀ ri ∈ r6List, r6Fp ri ≠ fp := by
 induction r6List with
 | nil => intro ri hri; simp at hri
 | cons r rest ih =>
   unfold findFp6 at h
   by_cases heq : r6Fp r = fp
   · simp [heq] at h
   · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at h
     intro ri hri
     rcases List.mem_cons.1 hri with rfl | hm
     · exact heq
     · exact ih h ri hm
private def evalR6AutStep (cutsForRi : List (Int × Nat × Nat × Int))
   (sosForRi : List (Nat × (Nat → Nat → Int))) (ed : Bool) (m0 m1 c : Nat) : Int :=
 evalNat (pm6 c m0) fun pm0 =>
 evalNat (pm6 c m1) fun pm1 =>
 let cSum := foldSumInt (fun x => x.1 * cut6F x.2.1 x.2.2.1 x.2.2.2 ed pm0 pm1) cutsForRi 0
 let sSum := foldSumInt (fun b => 5383840 * sos6TermGo b.2 pm0 pm1 b.1 0) sosForRi 0
 cSum + sSum
private def evalR6SubStep (r6List : List Nat) (r6Graph : Nat → Nat) (r6Auts : Nat → List Nat) (r6Fp : Nat → Nat)
   (cutsByRi : Nat → List (Int × Nat × Nat × Int)) (sosByRi : Nat → List (Nat × (Nat → Nat → Int))) (g : Nat)
   (t : Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8) : Option Int :=
 let (s0, s1, s2, s3, s4, s5, u, v) := t
 let S := [s0.val, s1.val, s2.val, s3.val, s4.val, s5.val]
 match findFp6 r6List r6Fp (fpF g S) with
 | none => some 0
 | some ri =>
   let R := r6Graph ri
   match findEmb6 g R s0.val s1.val s2.val s3.val s4.val s5.val with
   | none => none
   | some code =>
     if !checkEmb 6 g R code S then none
     else
       evalNat (decPerm code 0) fun e0 => evalNat (decPerm code 1) fun e1 =>
       evalNat (decPerm code 2) fun e2 => evalNat (decPerm code 3) fun e3 =>
       evalNat (decPerm code 4) fun e4 => evalNat (decPerm code 5) fun e5 =>
       evalNat (mask6F g e0 e1 e2 e3 e4 e5 u.val) fun m0 =>
       evalNat (mask6F g e0 e1 e2 e3 e4 e5 v.val) fun m1 =>
       some (foldSumInt (evalR6AutStep (cutsByRi ri) (sosByRi ri) (adj8 g u.val v.val) m0 m1) (r6Auts ri) 0)
private def evalR6AllC (r6List : List Nat) (r6Graph : Nat → Nat) (r6Auts : Nat → List Nat) (r6Fp : Nat → Nat)
   (cutsByRi : Nat → List (Int × Nat × Nat × Int)) (sosByRi : Nat → List (Nat × (Nat → Nat → Int))) (g : Nat) : Option Int :=
 foldSumOptInt (evalR6SubStep r6List r6Graph r6Auts r6Fp cutsByRi sosByRi g) sub6Data 0
private lemma fpGraph_eq_fpSubC6 {R : Nat} (hsymR : isSymLoopless 6 R = true) :
   fpGraph (graphOfNat 6 R) = fpSubC R [0, 1, 2, 3, 4, 5] := by
 unfold fpSubC fpGraph; rw [insSort_eq_mergeSort]
 have huniv : (Finset.univ : Finset (Fin 6)).val = ↑(List.finRange 6) := by ext x; simp [List.count_finRange]
 rw [huniv, Multiset.map_coe, Multiset.coe_sort]
 congr 3
 have hdegR : ∀ i : Fin 6, degInList R [0, 1, 2, 3, 4, 5] i.val = ∑ j : Fin 6, if (graphOfNat 6 R).Adj i j then 1 else 0 := fun i => by
   rw [sum_fin_eq_list_map]; unfold degInList
   simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil, graphOfNat_adj_iff hsymR]; rfl
 have hvcR : ∀ i : Fin 6, vCodeInList R [0, 1, 2, 3, 4, 5] i.val = vCode (graphOfNat 6 R) i := fun i => by
   unfold vCodeInList vCode; rw [hdegR i]; congr 1
   rw [sum_fin_eq_list_map]
   simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil, graphOfNat_adj_iff hsymR]; rfl
 simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil, ← hvcR]; rfl
private lemma list_sum_swap {α β : Type*} (L1 : List α) (L2 : List β) (f : α → β → Int) :
   (L1.map fun a => (L2.map fun b => f a b).sum).sum =
     (L2.map fun b => (L1.map fun a => f a b).sum).sum := by
 induction L1 with
 | nil => simp
 | cons a as ih =>
   simp only [List.map_cons, List.sum_cons, ih]
   clear ih
   induction L2 with
   | nil => simp
   | cons b bs ih2 =>
     simp only [List.map_cons, List.sum_cons]; linarith
private lemma evalR6AutStep_eq {g R code c : Nat} (hsym : isSymLoopless 8 g = true)
   (hsymR : isSymLoopless 6 R = true) (hpc : isPermPack 6 c = true)
   (rC : Fin 6 ↪ Fin 8) (hrC_val : ∀ i : Fin 6, (rC i).val = decPerm code i.val)
   {u v : Fin 8} (huv : u ≠ v)
   (hcompl : (Finset.univ.image rC)ᶜ = {u, v})
   (cutsForRi : List (Int × Nat × Nat × Int)) (sosForRi : List (Nat × (Nat → Nat → Int)))
   (hrr_ok : ∀ x ∈ cutsForRi, x.2.2.2 = rrConstC R x.2.1) :
   let G := graphOfNat 8 g
   let r := (permOfCode (s := 6) c).toEmbedding.trans rC
   ((cutsForRi.map fun x => x.1 * ∑ u' ∈ (univ.image r)ᶜ, ∑ v' ∈ ((univ.image r)ᶜ).erase u',
     ((if G.Adj u' v' then 306 * wPair (dec4 x.2.2.1 (mask6OfBool fun i => decide (G.Adj u' (r i))))
         (dec4 x.2.2.1 (mask6OfBool fun i => decide (G.Adj v' (r i)))) else 0) +
      (∑ i : Fin 6, if G.Adj (r i) u' then
         36 * wPair (dec4 x.2.1 i.val) (dec4 x.2.2.1 (mask6OfBool fun j => decide (G.Adj u' (r j)))) else 0) +
      (∑ i : Fin 6, ∑ j : Fin 6, if (graphOfNat 6 R).Adj i j then
         wPair (dec4 x.2.1 i.val) (dec4 x.2.1 j.val) else 0) - 64 * 48)).sum +
    (sosForRi.map fun b => 5383840 * ∑ k : Fin b.1,
     ∑ p ∈ (univ.image r)ᶜ.powersetCard 1 ×ˢ (univ.image r)ᶜ.powersetCard 1,
       wCoeff 1 (p.1 ∩ p.2).card * (b.2 k.val (fk6N G r p.1) * b.2 k.val (fk6N G r p.2))).sum) =
   evalR6AutStep cutsForRi sosForRi (adj8 g u.val v.val)
     (mask6C g (decPerm code 0) (decPerm code 1) (decPerm code 2) (decPerm code 3) (decPerm code 4) (decPerm code 5) u.val)
     (mask6C g (decPerm code 0) (decPerm code 1) (decPerm code 2) (decPerm code 3) (decPerm code 4) (decPerm code 5) v.val) c := by
 intro G r
 have himg_r : (Finset.univ.image r)ᶜ = {u, v} := by
   have h1 : Finset.univ.image r = Finset.univ.image rC := by
     ext x; simp only [mem_image, mem_univ, true_and, r, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
     exact ⟨fun ⟨i, hi⟩ => ⟨permOfCode c i, hi⟩, fun ⟨j, hj⟩ => ⟨(permOfCode c).symm j, by simpa using hj⟩⟩
   rw [h1]; exact hcompl
 have hm_base : ∀ w : Fin 8, fk6N G rC {w} =
     mask6C g (decPerm code 0) (decPerm code 1) (decPerm code 2) (decPerm code 3) (decPerm code 4) (decPerm code 5) w.val := fun w => by
   unfold fk6N mask6C; rw [sum_singleton, Fin.sum_univ_six]
   simp only [G, graphOfNat_adj_iff hsym, hrC_val 0, hrC_val 1, hrC_val 2, hrC_val 3, hrC_val 4, hrC_val 5]; rfl
 have hm_perm : ∀ w : Fin 8, mask6OfBool (fun i => decide (G.Adj w (r i))) =
     permMask6Code c (mask6C g (decPerm code 0) (decPerm code 1) (decPerm code 2) (decPerm code 3) (decPerm code 4) (decPerm code 5) w.val) := fun w => by
   rw [← hm_base w, ← fk6N_aut_code rC hpc w]
   unfold mask6OfBool fk6N; rw [sum_singleton]
   refine sum_congr rfl fun i _ => by simp [G, r]
 unfold evalR6AutStep; simp only [evalNat_eq, pm6_eq, cut6F_eq, foldSumInt_eq, zero_add]
 congr 1
 · congr 1; refine List.map_congr_left fun x hx => ?_
   congr 1
   rw [himg_r, sum_pair_offdiag huv]
   unfold cut6TermC; simp only [evalNat_eq, evalInt_eq]
   rw [← hm_perm u, ← hm_perm v, hrr_ok x hx, rrConstC_eq hsymR]
   have hbit6 : ∀ w : Fin 8, ∀ i : Fin 6,
       ((mask6OfBool (fun j => decide (G.Adj w (r j))) / 2 ^ i.val) % 2 == 1) = decide (G.Adj (r i) w) := by
     intro w i; unfold mask6OfBool
     rw [sum_pow2_bit (fun j => decide (G.Adj w (r j))) i]
     by_cases h : G.Adj (r i) w
     · have h' : G.Adj w (r i) := (G.adj_comm _ _).1 h; simp [h, h']
     · have h' : ¬ G.Adj w (r i) := fun h2 => h ((G.adj_comm _ _).1 h2); simp [h, h']
   have hsum_u : ∀ w : Fin 8,
       (∑ i : Fin 6, if G.Adj (r i) w then 36 * wPair (dec4 x.2.1 i.val) (dec4 x.2.2.1 (mask6OfBool fun j => decide (G.Adj w (r j)))) else 0) =
       (if mask6OfBool (fun j => decide (G.Adj w (r j))) % 2 == 1 then 36 * wPair (dec4 x.2.1 0) (dec4 x.2.2.1 (mask6OfBool fun j => decide (G.Adj w (r j)))) else 0) +
       (if mask6OfBool (fun j => decide (G.Adj w (r j))) / 2 % 2 == 1 then 36 * wPair (dec4 x.2.1 1) (dec4 x.2.2.1 (mask6OfBool fun j => decide (G.Adj w (r j)))) else 0) +
       (if mask6OfBool (fun j => decide (G.Adj w (r j))) / 4 % 2 == 1 then 36 * wPair (dec4 x.2.1 2) (dec4 x.2.2.1 (mask6OfBool fun j => decide (G.Adj w (r j)))) else 0) +
       (if mask6OfBool (fun j => decide (G.Adj w (r j))) / 8 % 2 == 1 then 36 * wPair (dec4 x.2.1 3) (dec4 x.2.2.1 (mask6OfBool fun j => decide (G.Adj w (r j)))) else 0) +
       (if mask6OfBool (fun j => decide (G.Adj w (r j))) / 16 % 2 == 1 then 36 * wPair (dec4 x.2.1 4) (dec4 x.2.2.1 (mask6OfBool fun j => decide (G.Adj w (r j)))) else 0) +
       (if mask6OfBool (fun j => decide (G.Adj w (r j))) / 32 % 2 == 1 then 36 * wPair (dec4 x.2.1 5) (dec4 x.2.2.1 (mask6OfBool fun j => decide (G.Adj w (r j)))) else 0) := by
     intro w; rw [Fin.sum_univ_six]
     have h0 := hbit6 w 0; have h1 := hbit6 w 1; have h2 := hbit6 w 2
     have h3 := hbit6 w 3; have h4 := hbit6 w 4; have h5 := hbit6 w 5
     simp only [Fin.val_zero, pow_zero, Nat.div_one] at h0
     simp only [Fin.val_one, pow_one] at h1
     change (mask6OfBool (fun j => decide (G.Adj w (r j))) / 4 % 2 == 1) = decide (G.Adj (r 2) w) at h2
     change (mask6OfBool (fun j => decide (G.Adj w (r j))) / 8 % 2 == 1) = decide (G.Adj (r 3) w) at h3
     change (mask6OfBool (fun j => decide (G.Adj w (r j))) / 16 % 2 == 1) = decide (G.Adj (r 4) w) at h4
     change (mask6OfBool (fun j => decide (G.Adj w (r j))) / 32 % 2 == 1) = decide (G.Adj (r 5) w) at h5
     simp only [h0, h1, h2, h3, h4, h5, decide_eq_true_eq]; rfl
   rw [hsum_u u, hsum_u v]
   have hadj_uv : G.Adj u v ↔ adj8 g u.val v.val = true := graphOfNat_adj_iff hsym _ _
   have hadj_vu : G.Adj v u ↔ adj8 g u.val v.val = true := by rw [G.adj_comm]; exact hadj_uv
   rw [hadj_uv, hadj_vu]
   by_cases hed : adj8 g u.val v.val = true
   · simp only [hed, ↓reduceIte, wPair_symm]; ring
   · simp only [hed, Bool.false_eq_true, ↓reduceIte]; ring
 · congr 1; refine List.map_congr_left fun b _ => ?_
   congr 1
   rw [sos6TermGo_eq, zero_add, ← Fin.sum_univ_eq_sum_range]
   refine sum_congr rfl fun k _ => ?_
   have hp1 : ({u, v} : Finset (Fin 8)).powersetCard 1 = {{u}, {v}} := by
     ext A; simp only [mem_powersetCard, mem_insert, mem_singleton, Finset.card_eq_one]
     constructor
     · rintro ⟨hsub, ⟨w, rfl⟩⟩
       have hw : w ∈ ({u, v} : Finset (Fin 8)) := hsub (mem_singleton_self w)
       simp only [mem_insert, mem_singleton] at hw
       rcases hw with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl
     · rintro (rfl | rfl)
       · exact ⟨by simp, ⟨u, rfl⟩⟩
       · exact ⟨by simp, ⟨v, rfl⟩⟩
   rw [himg_r, hp1, Finset.sum_product]
   have hne_s : ({u} : Finset (Fin 8)) ≠ {v} := fun h => huv (Finset.singleton_injective h)
   rw [sum_pair hne_s, sum_pair hne_s, sum_pair hne_s]
   have hdisj : (({u} : Finset (Fin 8)) ∩ {v}).card = 0 := by
     rw [card_eq_zero, Finset.eq_empty_iff_forall_notMem]
     intro x hx; rcases mem_inter.1 hx with ⟨h1, h2⟩
     exact huv ((mem_singleton.1 h1).symm.trans (mem_singleton.1 h2))
   have hdisj' : (({v} : Finset (Fin 8)) ∩ {u}).card = 0 := by rw [Finset.inter_comm]; exact hdisj
   have hself1 : (({u} : Finset (Fin 8)) ∩ {u}).card = 1 := by simp
   have hself2 : (({v} : Finset (Fin 8)) ∩ {v}).card = 1 := by simp
   have hw10 : wCoeff 1 0 = 17 := by decide
   have hw11 : wCoeff 1 1 = 1 := by decide
   rw [hself1, hself2, hdisj, hdisj', hw10, hw11]
   rw [← hm_base u, ← hm_base v, ← fk6N_aut_code rC hpc u, ← fk6N_aut_code rC hpc v]
   ring
private lemma evalR6AllC_eq (r6List : List Nat) (r6Graph : Nat → Nat) (r6Auts : Nat → List Nat) (r6Fp : Nat → Nat)
   (cutsByRi : Nat → List (Int × Nat × Nat × Int)) (sosByRi : Nat → List (Nat × (Nat → Nat → Int)))
   (hr6_sym : ∀ ri ∈ r6List, isSymLoopless 6 (r6Graph ri) = true)
   (hr6_aut : ∀ ri ∈ r6List, autListOk 6 (r6Graph ri) (r6Auts ri) = true)
   (hr6_fp : ∀ ri ∈ r6List, r6Fp ri = fpSubC (r6Graph ri) [0, 1, 2, 3, 4, 5])
   (hr6_nodup : (r6List.map r6Fp).Nodup)
   (hrr_ok : ∀ ri ∈ r6List, ∀ x ∈ cutsByRi ri, x.2.2.2 = rrConstC (r6Graph ri) x.2.1)
   {g : Nat} (hsym : isSymLoopless 8 g = true) {score : Int}
   (heval : evalR6AllC r6List r6Graph r6Auts r6Fp cutsByRi sosByRi g = some score) :
   (r6List.map fun ri =>
     ((cutsByRi ri).map fun x => x.1 * ∑ π : Equiv.Perm (Fin 8),
       F_cut6 (graphOfNat 6 (r6Graph ri)) (fun i => dec4 x.2.1 i.val)
         (fun m => dec4 x.2.2.1 (mask6OfBool m)) ((graphOfNat 8 g).comap π)).sum +
     ((sosByRi ri).map fun b => 5383840 * ∑ k : Fin b.1, ∑ π : Equiv.Perm (Fin 8),
       F_sos8 (s := 6) (d := 1) rfl (graphOfNat 6 (r6Graph ri))
         (fun G S => b.2 k.val (fk6N G (Fin.castLEEmb (by decide)) S)) ((graphOfNat 8 g).comap π)).sum).sum =
     score := by
 set G := graphOfNat 8 g
 have hsub6 := sub6Data_ok
 let embOfSub6 : Nat → Finset (Fin 8) → Option (Fin 6 ↪ Fin 8) := fun ri S =>
   if h : ∃ r : Fin 6 ↪ Fin 8, Finset.univ.image r = S ∧
       ∀ i j : Fin 6, G.Adj (r i) (r j) ↔ (graphOfNat 6 (r6Graph ri)).Adj i j
   then some h.choose else none
 have h_some6 : ∀ ri, ∀ S ∈ (univ : Finset (Fin 8)).powersetCard 6, ∀ r0 : Fin 6 ↪ Fin 8,
     embOfSub6 ri S = some r0 → Finset.univ.image r0 = S ∧
       ∀ i j : Fin 6, G.Adj (r0 i) (r0 j) ↔ (graphOfNat 6 (r6Graph ri)).Adj i j := by
   intro ri S _ r0 hr0
   by_cases h : ∃ r : Fin 6 ↪ Fin 8, Finset.univ.image r = S ∧
       ∀ i j : Fin 6, G.Adj (r i) (r j) ↔ (graphOfNat 6 (r6Graph ri)).Adj i j
   · simp only [embOfSub6, h, ↓reduceDIte, Option.some.injEq] at hr0; subst hr0; exact h.choose_spec
   · simp [embOfSub6, h] at hr0
 have h_none6 : ∀ ri, ∀ S ∈ (univ : Finset (Fin 8)).powersetCard 6, embOfSub6 ri S = none →
     ¬ ∃ r : Fin 6 ↪ Fin 8, Finset.univ.image r = S ∧
       ∀ i j : Fin 6, G.Adj (r i) (r j) ↔ (graphOfNat 6 (r6Graph ri)).Adj i j := by
   intro ri S _ hno h; unfold embOfSub6 at hno; simp [h] at hno
 let riSubVal (ri : Nat) (t : Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8) : Int :=
   match embOfSub6 ri {t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1} with
   | none => 0
   | some r0 =>
     ∑ τ ∈ (univ : Finset (Equiv.Perm (Fin 6))).filter (isAut (graphOfNat 6 (r6Graph ri))),
       let r := τ.toEmbedding.trans r0
       ((cutsByRi ri).map fun x => x.1 *
         ∑ u ∈ (univ.image r)ᶜ, ∑ v ∈ ((univ.image r)ᶜ).erase u,
           ((if G.Adj u v then 306 * wPair (dec4 x.2.2.1 (mask6OfBool fun i => decide (G.Adj u (r i))))
               (dec4 x.2.2.1 (mask6OfBool fun i => decide (G.Adj v (r i)))) else 0) +
            (∑ i : Fin 6, if G.Adj (r i) u then
               36 * wPair (dec4 x.2.1 i.val) (dec4 x.2.2.1 (mask6OfBool fun j => decide (G.Adj u (r j)))) else 0) +
            (∑ i : Fin 6, ∑ j : Fin 6, if (graphOfNat 6 (r6Graph ri)).Adj i j then
               wPair (dec4 x.2.1 i.val) (dec4 x.2.1 j.val) else 0) - 64 * 48)).sum +
       ((sosByRi ri).map fun b => 5383840 * ∑ k : Fin b.1,
         ∑ p ∈ (univ.image r)ᶜ.powersetCard 1 ×ˢ (univ.image r)ᶜ.powersetCard 1,
           wCoeff 1 (p.1 ∩ p.2).card * (b.2 k.val (fk6N G r p.1) * b.2 k.val (fk6N G r p.2))).sum
 have hri_eq : ∀ ri ∈ r6List,
     (((cutsByRi ri).map fun x => x.1 * ∑ π : Equiv.Perm (Fin 8),
       F_cut6 (graphOfNat 6 (r6Graph ri)) (fun i => dec4 x.2.1 i.val)
         (fun m => dec4 x.2.2.1 (mask6OfBool m)) (G.comap π)).sum +
      ((sosByRi ri).map fun b => 5383840 * ∑ k : Fin b.1, ∑ π : Equiv.Perm (Fin 8),
       F_sos8 (s := 6) (d := 1) rfl (graphOfNat 6 (r6Graph ri))
         (fun G' S => b.2 k.val (fk6N G' (Fin.castLEEmb (by decide)) S)) (G.comap π)).sum) =
     (sub6Data.map (riSubVal ri)).sum := by
   intro ri _
   have hcut_rw : ∀ x : Int × Nat × Nat × Int,
       x.1 * (∑ π : Equiv.Perm (Fin 8), F_cut6 (graphOfNat 6 (r6Graph ri)) (fun i => dec4 x.2.1 i.val)
         (fun m => dec4 x.2.2.1 (mask6OfBool m)) (G.comap π)) =
       (sub6Data.map fun t => match embOfSub6 ri {t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1} with
         | none => 0
         | some r0 => ∑ τ ∈ (univ : Finset (Equiv.Perm (Fin 6))).filter (isAut (graphOfNat 6 (r6Graph ri))),
             let r := τ.toEmbedding.trans r0
             x.1 * ∑ u ∈ (univ.image r)ᶜ, ∑ v ∈ ((univ.image r)ᶜ).erase u,
               ((if G.Adj u v then 306 * wPair (dec4 x.2.2.1 (mask6OfBool fun i => decide (G.Adj u (r i))))
                   (dec4 x.2.2.1 (mask6OfBool fun i => decide (G.Adj v (r i)))) else 0) +
                (∑ i : Fin 6, if G.Adj (r i) u then
                   36 * wPair (dec4 x.2.1 i.val) (dec4 x.2.2.1 (mask6OfBool fun j => decide (G.Adj u (r j)))) else 0) +
                (∑ i : Fin 6, ∑ j : Fin 6, if (graphOfNat 6 (r6Graph ri)).Adj i j then
                   wPair (dec4 x.2.1 i.val) (dec4 x.2.1 j.val) else 0) - 64 * 48)).sum := by
     intro x
     rw [symm_cut6_eq, mul_sum, sum_emb_by_subset_aut G (graphOfNat 6 (r6Graph ri)) _ (embOfSub6 ri) (h_some6 ri) (h_none6 ri)]
     rw [sum_powersetCard_eq_list sub6Data (fun t => ({t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1} : Finset (Fin 8)))
       _ _ hsub6.1 hsub6.2.1]
     congr 1; refine List.map_congr_left fun t _ => ?_
     cases embOfSub6 ri {t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1} <;> rfl
   have hsos_rw : ∀ b : Nat × (Nat → Nat → Int),
       5383840 * (∑ k : Fin b.1, ∑ π : Equiv.Perm (Fin 8),
         F_sos8 (s := 6) (d := 1) rfl (graphOfNat 6 (r6Graph ri))
           (fun G' S => b.2 k.val (fk6N G' (Fin.castLEEmb (by decide)) S)) (G.comap π)) =
       (sub6Data.map fun t => match embOfSub6 ri {t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1} with
         | none => 0
         | some r0 => ∑ τ ∈ (univ : Finset (Equiv.Perm (Fin 6))).filter (isAut (graphOfNat 6 (r6Graph ri))),
             let r := τ.toEmbedding.trans r0
             5383840 * ∑ k : Fin b.1,
               ∑ p ∈ (univ.image r)ᶜ.powersetCard 1 ×ˢ (univ.image r)ᶜ.powersetCard 1,
                 wCoeff 1 (p.1 ∩ p.2).card * (b.2 k.val (fk6N G r p.1) * b.2 k.val (fk6N G r p.2))).sum := by
     intro b
     have hk : ∀ k : Fin b.1,
         (∑ π : Equiv.Perm (Fin 8), F_sos8 (s := 6) (d := 1) rfl (graphOfNat 6 (r6Graph ri))
           (fun G' S => b.2 k.val (fk6N G' (Fin.castLEEmb (by decide)) S)) (G.comap π)) =
         ∑ r ∈ (univ : Finset (Fin 6 ↪ Fin 8)).filter (fun r => ∀ i j : Fin 6, G.Adj (r i) (r j) ↔ (graphOfNat 6 (r6Graph ri)).Adj i j),
           ∑ p ∈ (univ.image r)ᶜ.powersetCard 1 ×ˢ (univ.image r)ᶜ.powersetCard 1,
             wCoeff 1 (p.1 ∩ p.2).card * (b.2 k.val (fk6N G r p.1) * b.2 k.val (fk6N G r p.2)) := fun k =>
       symm_sos8_eq (s := 6) (d := 1) rfl G (graphOfNat 6 (r6Graph ri))
         (fun G' S => b.2 k.val (fk6N G' (Fin.castLEEmb (by decide)) S))
         (fun r S => b.2 k.val (fk6N G r S)) (fun g' S _ => by rw [fk6N_comap])
     simp_rw [hk]; rw [Finset.sum_comm, mul_sum,
       sum_emb_by_subset_aut G (graphOfNat 6 (r6Graph ri)) _ (embOfSub6 ri) (h_some6 ri) (h_none6 ri)]
     rw [sum_powersetCard_eq_list sub6Data (fun t => ({t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1} : Finset (Fin 8)))
       _ _ hsub6.1 hsub6.2.1]
     congr 1; refine List.map_congr_left fun t _ => ?_
     cases embOfSub6 ri {t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1} <;> rfl
   simp_rw [hcut_rw, hsos_rw]
   rw [list_sum_swap (cutsByRi ri) sub6Data, list_sum_swap (sosByRi ri) sub6Data]
   have hadd_list : ∀ {α : Type} (L : List α) (f1 f2 : α → Int), (L.map f1).sum + (L.map f2).sum = (L.map fun x => f1 x + f2 x).sum := by
     intro α L f1 f2; induction L with
     | nil => simp
     | cons a as ih => simp only [List.map_cons, List.sum_cons]; linarith
   rw [hadd_list sub6Data]
   congr 1; refine List.map_congr_left fun t _ => ?_
   unfold riSubVal
   cases embOfSub6 ri {t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1} with
   | none => simp
   | some r0 =>
     dsimp only
     have hswap_fin : ∀ {α : Type} (L : List α) (T : Finset (Equiv.Perm (Fin 6))) (F : α → Equiv.Perm (Fin 6) → Int),
         (L.map fun a => ∑ τ ∈ T, F a τ).sum = ∑ τ ∈ T, (L.map fun a => F a τ).sum := by
       intro α L T F; induction L with
       | nil => simp
       | cons a as ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]
     rw [hswap_fin (cutsByRi ri), hswap_fin (sosByRi ri), ← Finset.sum_add_distrib]
 have hmap_ri : (r6List.map fun ri =>
     ((cutsByRi ri).map fun x => x.1 * ∑ π : Equiv.Perm (Fin 8),
       F_cut6 (graphOfNat 6 (r6Graph ri)) (fun i => dec4 x.2.1 i.val)
         (fun m => dec4 x.2.2.1 (mask6OfBool m)) (G.comap π)).sum +
     ((sosByRi ri).map fun b => 5383840 * ∑ k : Fin b.1, ∑ π : Equiv.Perm (Fin 8),
       F_sos8 (s := 6) (d := 1) rfl (graphOfNat 6 (r6Graph ri))
         (fun G' S => b.2 k.val (fk6N G' (Fin.castLEEmb (by decide)) S)) (G.comap π)).sum) =
     r6List.map fun ri => (sub6Data.map (riSubVal ri)).sum :=
   List.map_congr_left fun ri hri => hri_eq ri hri
 rw [hmap_ri, list_sum_swap r6List sub6Data]
 rw [← zero_add (List.map _ sub6Data).sum]
 refine foldSumOptInt_sound (evalR6SubStep r6List r6Graph r6Auts r6Fp cutsByRi sosByRi g)
   (fun t => (r6List.map fun ri => riSubVal ri t).sum) sub6Data 0 score ?_ heval
 · intro t ht val hval
   have hok_t := List.all_eq_true.1 hsub6.2.2 t ht
   simp only [Bool.and_eq_true, beq_iff_eq] at hok_t
   obtain ⟨hcompl_t, hnd_t⟩ := hok_t
   have hnd8 : ([t.1.val, t.2.1.val, t.2.2.1.val, t.2.2.2.1.val, t.2.2.2.2.1.val, t.2.2.2.2.2.1.val,
       t.2.2.2.2.2.2.1.val, t.2.2.2.2.2.2.2.val] : List Nat).Nodup := of_decide_eq_true hnd_t
   let Slist := [t.1.val, t.2.1.val, t.2.2.1.val, t.2.2.2.1.val, t.2.2.2.2.1.val, t.2.2.2.2.2.1.val]
   let Sset : Finset (Fin 8) := {t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1}
   have hnd6 : Slist.Nodup := by
     simp only [Slist, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hnd8 ⊢
     exact ⟨⟨hnd8.1.1, hnd8.1.2.1, hnd8.1.2.2.1, hnd8.1.2.2.2.1, hnd8.1.2.2.2.2.1⟩,
       ⟨hnd8.2.1.1, hnd8.2.1.2.1, hnd8.2.1.2.2.1, hnd8.2.1.2.2.2.1⟩,
       ⟨hnd8.2.2.1.1, hnd8.2.2.1.2.1, hnd8.2.2.1.2.2.1⟩,
       ⟨hnd8.2.2.2.1.1, hnd8.2.2.2.1.2.1⟩, hnd8.2.2.2.2.1.1⟩
   have huv : t.2.2.2.2.2.2.1 ≠ t.2.2.2.2.2.2.2 := by
     simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hnd8
     exact fun h => hnd8.2.2.2.2.2.2 (congrArg Fin.val h)
   have henum_inj : Function.Injective (get6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1) := get6_inj hnd6
   let enumS : Fin 6 ↪ Fin 8 := ⟨get6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1, henum_inj⟩
   have henum_img : Finset.univ.image enumS = Sset := by
     ext x; simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton, Sset]
     constructor
     · rintro ⟨i, rfl⟩; fin_cases i <;> simp [enumS, get6]
     · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
         first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩
   have hfpS : fpGraph (G.comap enumS) = fpSubC g Slist := (fpSubC_eq_fpGraph hsym enumS).symm
   have hzero_of_ne : ∀ ri ∈ r6List, r6Fp ri ≠ fpSubC g Slist → riSubVal ri t = 0 := by
     intro ri hri hne
     have hfpR : fpGraph (graphOfNat 6 (r6Graph ri)) = r6Fp ri := by
       rw [hr6_fp ri hri]; exact fpGraph_eq_fpSubC6 (hr6_sym ri hri)
     have hno := fpGraph_ne_no_emb G (graphOfNat 6 (r6Graph ri)) Sset enumS henum_img
       (by rw [hfpS, hfpR]; exact hne.symm)
     have hn : embOfSub6 ri Sset = none := by unfold embOfSub6; simp [hno]
     dsimp only [riSubVal]
     rw [show ({t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1} : Finset (Fin 8)) = Sset from rfl, hn]
   unfold evalR6SubStep at hval; dsimp only at hval; rw [fpF_eq] at hval
   rw [show [t.1.val, t.2.1.val, t.2.2.1.val, t.2.2.2.1.val, t.2.2.2.2.1.val, t.2.2.2.2.2.1.val] = Slist from rfl] at hval
   cases hfp : findFp6 r6List r6Fp (fpSubC g Slist) with
   | none =>
     simp only [hfp, Option.some.injEq] at hval; subst hval
     have hne_all := findFp6_none r6List r6Fp (fpSubC g Slist) hfp
     have hz : ∀ ri ∈ r6List, riSubVal ri t = 0 := fun ri hri => hzero_of_ne ri hri (hne_all ri hri)
     have hmap0 : r6List.map (fun ri => riSubVal ri t) = r6List.map (fun _ => (0 : Int)) :=
       List.map_congr_left hz
     rw [hmap0]; induction r6List <;> simp [*]
   | some ri =>
     obtain ⟨hri_mem, hri_fp⟩ := findFp6_some r6List r6Fp (fpSubC g Slist) ri hfp
     simp only [hfp] at hval
     cases hfe : findEmb6 g (r6Graph ri) t.1.val t.2.1.val t.2.2.1.val t.2.2.2.1.val t.2.2.2.2.1.val t.2.2.2.2.2.1.val with
     | none => simp [hfe] at hval
     | some code =>
       simp only [hfe] at hval
       by_cases hchk : checkEmb 6 g (r6Graph ri) code Slist = true
       · simp only [hchk, Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalNat_eq, mask6F_eq, Option.some.injEq] at hval
         have hunique : (r6List.map fun r' => riSubVal r' t).sum = riSubVal ri t := by
           have hnodup_r6 : r6List.Nodup := List.Nodup.of_map r6Fp hr6_nodup
           have hne_other : ∀ r' ∈ r6List, r' ≠ ri → riSubVal r' t = 0 := by
             intro r' hr' hne'
             apply hzero_of_ne r' hr'
             intro heq_fp
             rw [← hri_fp] at heq_fp
             have hinj := (List.nodup_map_iff_inj_on hnodup_r6).1 hr6_nodup
             exact hne' (hinj r' hr' ri hri_mem heq_fp)
           rw [← List.sum_toFinset _ hnodup_r6]
           have hsingle : (∑ r' ∈ r6List.toFinset, riSubVal r' t) = riSubVal ri t := by
             rw [Finset.sum_eq_single ri]
             · intro r' hr' hne'; exact hne_other r' (List.mem_toFinset.1 hr') hne'
             · intro hnot; exact absurd (List.mem_toFinset.2 hri_mem) hnot
           exact hsingle
         rw [hunique]
         have hlt6 : ∀ x ∈ Slist, x < 8 := by
           intro x hx; simp only [Slist, List.mem_cons, List.not_mem_nil, or_false] at hx
           rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Fin.isLt _
         obtain ⟨rC, hrC_val, hrC_img, hrC_adj⟩ := checkEmb_sound hsym (hr6_sym ri hri_mem) rfl hnd6 hlt6 hchk
         have hrC_img' : Finset.univ.image rC = Sset := by
           rw [hrC_img]; ext x; simp [Slist, Sset, Fin.ext_iff]
         have hex_r : ∃ r : Fin 6 ↪ Fin 8, Finset.univ.image r = Sset ∧
             ∀ i j : Fin 6, G.Adj (r i) (r j) ↔ (graphOfNat 6 (r6Graph ri)).Adj i j := ⟨rC, hrC_img', hrC_adj⟩
         have hsome_r : ∃ r0, embOfSub6 ri Sset = some r0 := by
           unfold embOfSub6; simp only [hex_r, ↓reduceDIte]; exact ⟨_, rfl⟩
         obtain ⟨r0, hr0⟩ := hsome_r
         obtain ⟨hr0S, hr0Adj⟩ := h_some6 ri Sset (by rw [← hsub6.2.1]; exact List.mem_toFinset.2 (List.mem_map.2 ⟨t, ht, rfl⟩)) r0 hr0
         have hmem_c : ∀ i : Fin 6, ∃ j : Fin 6, rC j = r0 i := by
           intro i; rcases mem_image.1 (hrC_img'.symm ▸ hr0S ▸ mem_image_of_mem r0 (mem_univ i)) with ⟨j, _, hj⟩; exact ⟨j, hj⟩
         let ρ : Equiv.Perm (Fin 6) := Equiv.ofBijective (fun i => (hmem_c i).choose)
           (Finite.injective_iff_bijective.1 fun a b hab =>
             r0.injective ((hmem_c a).choose_spec.symm.trans ((congrArg rC hab).trans (hmem_c b).choose_spec)))
         have hρ_eq : ρ.toEmbedding.trans rC = r0 := by
           apply DFunLike.ext; intro i
           simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, ρ, Equiv.ofBijective_apply]
           exact (hmem_c i).choose_spec
         have hρ_aut : isAut (graphOfNat 6 (r6Graph ri)) ρ := by
           intro i j; rw [← hrC_adj, ← hr0Adj]; simp only [← hρ_eq, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]; rfl
         unfold riSubVal; simp only [show {t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1} = Sset from rfl, hr0]
         have hreidx : (∑ τ ∈ (univ : Finset (Equiv.Perm (Fin 6))).filter (isAut (graphOfNat 6 (r6Graph ri))),
             let r := τ.toEmbedding.trans r0
             ((cutsByRi ri).map fun x => x.1 * ∑ u ∈ (univ.image r)ᶜ, ∑ v ∈ ((univ.image r)ᶜ).erase u,
               ((if G.Adj u v then 306 * wPair (dec4 x.2.2.1 (mask6OfBool fun i => decide (G.Adj u (r i))))
                   (dec4 x.2.2.1 (mask6OfBool fun i => decide (G.Adj v (r i)))) else 0) +
                (∑ i : Fin 6, if G.Adj (r i) u then
                   36 * wPair (dec4 x.2.1 i.val) (dec4 x.2.2.1 (mask6OfBool fun j => decide (G.Adj u (r j)))) else 0) +
                (∑ i : Fin 6, ∑ j : Fin 6, if (graphOfNat 6 (r6Graph ri)).Adj i j then
                   wPair (dec4 x.2.1 i.val) (dec4 x.2.1 j.val) else 0) - 64 * 48)).sum +
             ((sosByRi ri).map fun b => 5383840 * ∑ k : Fin b.1,
               ∑ p ∈ (univ.image r)ᶜ.powersetCard 1 ×ˢ (univ.image r)ᶜ.powersetCard 1,
                 wCoeff 1 (p.1 ∩ p.2).card * (b.2 k.val (fk6N G r p.1) * b.2 k.val (fk6N G r p.2))).sum) =
           ∑ τ ∈ (univ : Finset (Equiv.Perm (Fin 6))).filter (isAut (graphOfNat 6 (r6Graph ri))),
             let r := τ.toEmbedding.trans rC
             ((cutsByRi ri).map fun x => x.1 * ∑ u ∈ (univ.image r)ᶜ, ∑ v ∈ ((univ.image r)ᶜ).erase u,
               ((if G.Adj u v then 306 * wPair (dec4 x.2.2.1 (mask6OfBool fun i => decide (G.Adj u (r i))))
                   (dec4 x.2.2.1 (mask6OfBool fun i => decide (G.Adj v (r i)))) else 0) +
                (∑ i : Fin 6, if G.Adj (r i) u then
                   36 * wPair (dec4 x.2.1 i.val) (dec4 x.2.2.1 (mask6OfBool fun j => decide (G.Adj u (r j)))) else 0) +
                (∑ i : Fin 6, ∑ j : Fin 6, if (graphOfNat 6 (r6Graph ri)).Adj i j then
                   wPair (dec4 x.2.1 i.val) (dec4 x.2.1 j.val) else 0) - 64 * 48)).sum +
             ((sosByRi ri).map fun b => 5383840 * ∑ k : Fin b.1,
               ∑ p ∈ (univ.image r)ᶜ.powersetCard 1 ×ˢ (univ.image r)ᶜ.powersetCard 1,
                 wCoeff 1 (p.1 ∩ p.2).card * (b.2 k.val (fk6N G r p.1) * b.2 k.val (fk6N G r p.2))).sum := by
           refine Finset.sum_nbij' (fun τ => ρ * τ) (fun τ => ρ⁻¹ * τ) ?_ ?_ ?_ ?_ ?_
           · intro τ hτ; exact mem_filter.2 ⟨mem_univ _, isAut_mul hρ_aut (mem_filter.1 hτ).2⟩
           · intro τ hτ; exact mem_filter.2 ⟨mem_univ _, isAut_mul (isAut_inv hρ_aut) (mem_filter.1 hτ).2⟩
           · intro τ _; simp
           · intro τ _; simp
           · intro τ _; have hc : (ρ * τ).toEmbedding.trans rC = τ.toEmbedding.trans r0 := by
               ext i; simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.Perm.mul_apply, ← hρ_eq]
             rw [hc]
         rw [hreidx, sum_aut_eq_list (by decide : 6 ≤ 8) (hr6_sym ri hri_mem) (r6Auts ri) (hr6_aut ri hri_mem)]
         rw [← hval, foldSumInt_eq, zero_add]
         exact congrArg List.sum (List.map_congr_left fun c hc => by
           have hpc : isPermPack 6 c = true := by
             have h1 := hr6_aut ri hri_mem; unfold autListOk at h1
             simp only [Bool.and_eq_true, List.all_eq_true] at h1; exact (h1.1.2 c hc).1
           exact evalR6AutStep_eq hsym (hr6_sym ri hri_mem) hpc rC hrC_val huv
             (hrC_img'.symm ▸ hcompl_t) (cutsByRi ri) (sosByRi ri) (hrr_ok ri hri_mem))
       · simp [hchk] at hval
private lemma sum_pow2_lt {k : ℕ} (hk : 0 < k) (f : Fin k → Bool) :
   (∑ i : Fin k, if f i then 2 ^ i.val else 0) < 2 ^ k := by
 calc _ ≤ ∑ i : Fin k, 2 ^ i.val := sum_le_sum fun i _ => by split_ifs <;> simp
   _ = ∑ m ∈ Finset.range k, 2 ^ m := by
       refine Finset.sum_nbij' (fun i => i.val) (fun m => if h : m < k then ⟨m, h⟩ else ⟨0, hk⟩) ?_ ?_ ?_ ?_ ?_
       · intro i _; exact mem_range.2 i.isLt
       · intro _ _; exact mem_univ _
       · intro i _; simp [i.isLt]
       · intro m hm; simp [mem_range.1 hm]
       · intro _ _; rfl
   _ < 2 ^ k := by
       have h1 := Nat.geomSum_eq (by decide : 2 ≤ 2) k; simp at h1
       have h2 : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
private def indepMask (g k mask : Nat) : Bool :=
 (List.range k).all fun u =>
   if (mask / (2 ^ u)) % 2 == 1 then
     (List.range u).all fun v => !(((mask / (2 ^ v)) % 2 == 1) && adj8 g u v)
   else true
private def extAdj (g k mask i j : Nat) : Bool :=
 if i == k then (if j < k then (mask / (2 ^ j)) % 2 == 1 else false)
 else if j == k then (if i < k then (mask / (2 ^ i)) % 2 == 1 else false)
 else adj8 g i j
private def decP (code i : Nat) : Nat := (code / (512 * 2 ^ (3 * i))) % 8
private def checkIso (gPrev k mask gDst code : Nat) : Bool :=
 let n := k + 1
 let rng := List.range n
 let inj := rng.all fun i =>
   evalNat (decP code i) fun pi => (pi < n) &&
     (List.range i).all fun j => pi != decP code j
 let adjOk := rng.all fun i =>
   evalNat (decP code i) fun pi =>
     (List.range i).all fun j => extAdj gPrev k mask pi (decP code j) == adj8 gDst i j
 inj && adjOk
private lemma checkIso_sound {gPrev k mask gDst code : Nat}
   (hPrev : isSymLoopless k gPrev = true) (hDst : isSymLoopless (k + 1) gDst = true)
   (hchk : checkIso gPrev k mask gDst code = true) :
   ∃ p : Equiv.Perm (Fin (k + 1)), ∀ i j : Fin (k + 1),
     (p i ≠ p j ∧ extAdj gPrev k mask (p i).val (p j).val = true) ↔
       (graphOfNat (k + 1) gDst).Adj i j := by
 unfold checkIso at hchk
 simp only [evalNat_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, bne_iff_ne,
   decide_eq_true_eq, beq_iff_eq] at hchk
 obtain ⟨hinj, hadj⟩ := hchk
 have hlt : ∀ i : Fin (k + 1), decP code i.val < k + 1 := fun i => (hinj i.val i.isLt).1
 let fn : Fin (k + 1) → Fin (k + 1) := fun i => ⟨decP code i.val, hlt i⟩
 have hfn_inj : Function.Injective fn := by
   intro a b hab
   have hval : decP code a.val = decP code b.val := congrArg Fin.val hab
   rcases lt_trichotomy a.val b.val with h | h | h
   · exact absurd hval.symm ((hinj b.val b.isLt).2 a.val h)
   · exact Fin.ext h
   · exact absurd hval ((hinj a.val a.isLt).2 b.val h)
 refine ⟨Equiv.ofBijective fn (Finite.injective_iff_bijective.1 hfn_inj), fun i j => ?_⟩
 rw [graphOfNat_adj_iff hDst]
 have hsymP : ∀ a b : Nat, a < k → b < k → adj8 gPrev a b = adj8 gPrev b a := by
   unfold isSymLoopless at hPrev
   simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hPrev
   intro a b ha hb; exact (hPrev a ha).2 b hb
 have hsymD : ∀ a b : Nat, a < k + 1 → b < k + 1 → adj8 gDst a b = adj8 gDst b a := by
   unfold isSymLoopless at hDst
   simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hDst
   intro a b ha hb; exact (hDst a ha).2 b hb
 have hlooD : ∀ a : Nat, a < k + 1 → adj8 gDst a a = false := by
   unfold isSymLoopless at hDst
   simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true'] at hDst
   intro a ha; exact (hDst a ha).1
 have hext_sym : ∀ a b : Nat, a < k + 1 → b < k + 1 → extAdj gPrev k mask a b = extAdj gPrev k mask b a := by
   intro a b ha hb; unfold extAdj
   by_cases hak : a = k <;> by_cases hbk : b = k
   · simp [hak, hbk]
   · have hbl : b < k := by omega
     simp [hak, hbk, hbl]
   · have hal : a < k := by omega
     simp [hak, hbk, hal]
   · have hal : a < k := by omega
     have hbl : b < k := by omega
     simp only [beq_iff_eq, hak, hbk, ↓reduceIte]; exact hsymP a b hal hbl
 simp only [Equiv.ofBijective_apply, fn]
 rcases lt_trichotomy i.val j.val with hij | hij | hij
 · have hne : (⟨decP code i.val, hlt i⟩ : Fin (k + 1)) ≠ ⟨decP code j.val, hlt j⟩ := fun h =>
     absurd (congrArg Fin.val h).symm ((hinj j.val j.isLt).2 i.val hij)
   have heq := hadj j.val j.isLt i.val hij
   rw [hext_sym (decP code i.val) (decP code j.val) (hlt i) (hlt j), heq, hsymD j.val i.val j.isLt i.isLt]
   simp [hne]
 · have heq : i = j := Fin.ext hij; subst heq; simp [hlooD i.val i.isLt]
 · have hne : (⟨decP code i.val, hlt i⟩ : Fin (k + 1)) ≠ ⟨decP code j.val, hlt j⟩ := fun h =>
     absurd (congrArg Fin.val h) ((hinj i.val i.isLt).2 j.val hij)
   have heq := hadj i.val i.isLt j.val hij
   rw [heq]; simp [hne]
private def checkRowGo (gNextGet : Nat → Nat) (nNext gPrev k : Nat) (codeAt : Nat → Nat) :
   Nat → Nat → Nat → Bool
 | 0, _, _ => true
 | fuel' + 1, mask, idx =>
   if indepMask gPrev k mask then
     evalNat (codeAt idx) fun code =>
       let dst := code % 512
       (dst < nNext) && checkIso gPrev k mask (gNextGet dst) code &&
         checkRowGo gNextGet nNext gPrev k codeAt fuel' (mask + 1) (idx + 1)
   else checkRowGo gNextGet nNext gPrev k codeAt fuel' (mask + 1) idx
private def checkRowP (gNextGet : Nat → Nat) (nNext gPrev k : Nat) (codeAt : Nat → Nat) (startIdx : Nat) : Bool :=
 checkRowGo gNextGet nNext gPrev k codeAt (2 ^ k) 0 startIdx
private lemma checkRowGo_sound (gNextGet : Nat → Nat) (nNext gPrev k : Nat) (codeAt : Nat → Nat) :
   ∀ (fuel start idx : Nat),
     checkRowGo gNextGet nNext gPrev k codeAt fuel start idx = true →
     ∀ mask : Nat, start ≤ mask → mask < start + fuel → indepMask gPrev k mask = true →
     ∃ code : Nat, code % 512 < nNext ∧ checkIso gPrev k mask (gNextGet (code % 512)) code = true := by
 intro fuel; induction fuel with
 | zero => intro start idx _ mask h1 h2 _; omega
 | succ fuel' ih =>
   intro start idx hgo mask h1 h2 hind
   unfold checkRowGo at hgo
   by_cases hstart : indepMask gPrev k start = true
   · simp only [hstart, ↓reduceIte, evalNat_eq, Bool.and_eq_true, decide_eq_true_eq] at hgo
     by_cases hm : mask = start
     · subst hm; exact ⟨codeAt idx, hgo.1.1, hgo.1.2⟩
     · exact ih (start + 1) (idx + 1) hgo.2 mask (by omega) (by omega) hind
   · simp only [hstart, Bool.false_eq_true, ↓reduceIte] at hgo
     have hm : mask ≠ start := fun h => hstart (h ▸ hind)
     exact ih (start + 1) idx hgo mask (by omega) (by omega) hind
private lemma canon_step {k nNext : Nat} (hk : 0 < k) (gNextGet : Nat → Nat) (gPrev : Nat)
   (codeAt : Nat → Nat) (startIdx : Nat)
   (hPrevSym : isSymLoopless k gPrev = true)
   (hNextSym : ∀ j < nNext, isSymLoopless (k + 1) (gNextGet j) = true)
   (hrow : checkRowP gNextGet nNext gPrev k codeAt startIdx = true)
   (G : SimpleGraph (Fin (k + 1))) (hG : G.CliqueFree 3)
   (π : Equiv.Perm (Fin k)) (hπ : G.comap Fin.castSuccEmb = (graphOfNat k gPrev).comap π) :
   ∃ j : Fin nNext, ∃ π' : Equiv.Perm (Fin (k + 1)), G = (graphOfNat (k + 1) (gNextGet j.val)).comap π' := by
 let f : Fin k → Bool := fun u => decide (G.Adj (π.symm u).castSucc (Fin.last k))
 let mask : Nat := ∑ u : Fin k, if f u then 2 ^ u.val else 0
 have hmlt : mask < 2 ^ k := sum_pow2_lt hk f
 have hbit : ∀ u : Fin k, ((mask / 2 ^ u.val) % 2 == 1) = f u := by
   intro u; rw [sum_pow2_bit f u]; cases f u <;> decide
 have hind : indepMask gPrev k mask = true := by
   unfold indepMask; simp only [List.all_eq_true, List.mem_range]; intro u hu
   by_cases hbu : ((mask / 2 ^ u) % 2 == 1) = true
   · simp only [hbu, ↓reduceIte, List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff]
     intro v hv
     by_cases hbv : ((mask / 2 ^ v) % 2 == 1) = true
     · right; by_contra hadj
       have hadj' : adj8 gPrev u v = true := by cases h : adj8 gPrev u v <;> simp_all
       have hfu : G.Adj (π.symm ⟨u, hu⟩).castSucc (Fin.last k) := by
         have := hbit ⟨u, hu⟩; rw [hbu] at this; exact of_decide_eq_true this.symm
       have hfv : G.Adj (π.symm ⟨v, by omega⟩).castSucc (Fin.last k) := by
         have := hbit ⟨v, by omega⟩; rw [hbv] at this; exact of_decide_eq_true this.symm
       have huv : G.Adj (π.symm ⟨u, hu⟩).castSucc (π.symm ⟨v, by omega⟩).castSucc := by
         have h1 : (G.comap Fin.castSuccEmb).Adj (π.symm ⟨u, hu⟩) (π.symm ⟨v, by omega⟩) := by
           rw [hπ]; simp only [comap_adj, Equiv.apply_symm_apply]
           exact (graphOfNat_adj_iff hPrevSym ⟨u, hu⟩ ⟨v, by omega⟩).2 hadj'
         exact h1
       exact hG {(π.symm ⟨u, hu⟩).castSucc, (π.symm ⟨v, by omega⟩).castSucc, Fin.last k}
         (is3Clique_triple_iff.2 ⟨huv, hfu, hfv⟩)
     · left; exact Bool.eq_false_iff.2 hbv
   · simp [hbu]
 obtain ⟨code, hdst, hiso⟩ := checkRowGo_sound gNextGet nNext gPrev k codeAt (2 ^ k) 0 startIdx hrow mask (Nat.zero_le _) (by omega) hind
 obtain ⟨p, hp⟩ := checkIso_sound hPrevSym (hNextSym (code % 512) hdst) hiso
 let π_ext : Equiv.Perm (Fin (k + 1)) :=
   { toFun := fun i => if h : i.val < k then (π ⟨i.val, h⟩).castSucc else Fin.last k
     invFun := fun i => if h : i.val < k then (π.symm ⟨i.val, h⟩).castSucc else Fin.last k
     left_inv := fun i => by
       by_cases h : i.val < k
       · simp only [h, ↓reduceDIte, Fin.val_castSucc, Fin.isLt, Fin.eta, Equiv.symm_apply_apply]; exact Fin.ext rfl
       · simp only [h, ↓reduceDIte, Fin.val_last, lt_irrefl]; exact Fin.ext (by have := i.isLt; simp; omega)
     right_inv := fun i => by
       by_cases h : i.val < k
       · simp only [h, ↓reduceDIte, Fin.val_castSucc, Fin.isLt, Fin.eta, Equiv.apply_symm_apply]; exact Fin.ext rfl
       · simp only [h, ↓reduceDIte, Fin.val_last, lt_irrefl]; exact Fin.ext (by have := i.isLt; simp; omega) }
 refine ⟨⟨code % 512, hdst⟩, π_ext.trans p.symm, ?_⟩
 ext a b; simp only [comap_adj, Equiv.trans_apply]
 rw [← hp (p.symm (π_ext a)) (p.symm (π_ext b)), Equiv.apply_symm_apply, Equiv.apply_symm_apply, π_ext.injective.ne_iff]
 by_cases ha : a.val < k <;> by_cases hb : b.val < k
 · have hpa : (π_ext a).val = (π ⟨a.val, ha⟩).val := by simp [π_ext, ha]
   have hpb : (π_ext b).val = (π ⟨b.val, hb⟩).val := by simp [π_ext, hb]
   have h1 : (π ⟨a.val, ha⟩).val ≠ k := by have := (π ⟨a.val, ha⟩).isLt; omega
   have h2 : (π ⟨b.val, hb⟩).val ≠ k := by have := (π ⟨b.val, hb⟩).isLt; omega
   have hext : extAdj gPrev k mask (π_ext a).val (π_ext b).val = adj8 gPrev (π ⟨a.val, ha⟩).val (π ⟨b.val, hb⟩).val := by
     rw [hpa, hpb]; unfold extAdj; simp [h1, h2]
   rw [hext, ← graphOfNat_adj_iff hPrevSym]
   have hGeq : G.Adj a b ↔ (G.comap Fin.castSuccEmb).Adj ⟨a.val, ha⟩ ⟨b.val, hb⟩ := by
     have ha' : (⟨a.val, ha⟩ : Fin k).castSucc = a := Fin.ext rfl
     have hb' : (⟨b.val, hb⟩ : Fin k).castSucc = b := Fin.ext rfl
     simp only [comap_adj, Fin.castSuccEmb_apply, ha', hb']
   rw [hGeq, hπ]; simp only [comap_adj]
   exact ⟨fun h => ⟨fun heq => G.loopless.irrefl a (heq ▸ hGeq.2 (by rw [hπ]; exact h)), h⟩, fun h => h.2⟩
 · have hbl : b = Fin.last k := Fin.ext (by have := b.isLt; simp; omega)
   have hpa : (π_ext a).val = (π ⟨a.val, ha⟩).val := by simp [π_ext, ha]
   have hpb : (π_ext b).val = k := by simp [π_ext, hb]
   have hlt1 : (π ⟨a.val, ha⟩).val < k := (π ⟨a.val, ha⟩).isLt
   have hext : extAdj gPrev k mask (π_ext a).val (π_ext b).val = f (π ⟨a.val, ha⟩) := by
     rw [hpa, hpb]; unfold extAdj
     have hne1 : (π ⟨a.val, ha⟩).val ≠ k := by omega
     simp only [beq_iff_eq, hne1, ↓reduceIte, hlt1]; exact hbit (π ⟨a.val, ha⟩)
   rw [hext]; simp only [f, Equiv.symm_apply_apply, decide_eq_true_eq]
   have haeq : (⟨a.val, ha⟩ : Fin k).castSucc = a := Fin.ext rfl
   rw [haeq, ← hbl]; exact ⟨fun h => ⟨G.ne_of_adj h, h⟩, fun h => h.2⟩
 · have hal : a = Fin.last k := Fin.ext (by have := a.isLt; simp; omega)
   have hpa : (π_ext a).val = k := by simp [π_ext, ha]
   have hpb : (π_ext b).val = (π ⟨b.val, hb⟩).val := by simp [π_ext, hb]
   have hlt2 : (π ⟨b.val, hb⟩).val < k := (π ⟨b.val, hb⟩).isLt
   have hext : extAdj gPrev k mask (π_ext a).val (π_ext b).val = f (π ⟨b.val, hb⟩) := by
     rw [hpa, hpb]; unfold extAdj; simp only [beq_self_eq_true, ↓reduceIte, hlt2]; exact hbit (π ⟨b.val, hb⟩)
   rw [hext]; simp only [f, Equiv.symm_apply_apply, decide_eq_true_eq]
   have hbeq : (⟨b.val, hb⟩ : Fin k).castSucc = b := Fin.ext rfl
   rw [hbeq, ← hal, G.adj_comm]; exact ⟨fun h => ⟨(G.ne_of_adj h).symm, h⟩, fun h => h.2⟩
 · have hal : a = Fin.last k := Fin.ext (by have := a.isLt; simp; omega)
   have hbl : b = Fin.last k := Fin.ext (by have := b.isLt; simp; omega)
   rw [hal, hbl]; simp
private def g1Get (_i : Nat) : Nat := 0x0
private def g2Get (i : Nat) : Nat := tb 0x20400 9 512 i
private def g3Get (i : Nat) : Nat := tb 0x30404400100000 18 262144 i
private def g4Get (i : Nat) : Nat := tb 0x1c202021800404301080c2000010c0c30310084020000000 27 134217728 i
private def g5Get (i : Nat) : Nat := tb 0xf10101010700101010300001010701101018301001018100000010303031c1c103030c1c003030c0c30201181460311180c102010814002010804000000000 36 68719476736 i
private def g6Get (i : Nat) : Nat := tb 0x3e4040404040f0020202020380001010104c800804a0906000000404040103230c1c780901010181c04008080c060200004061c23222118140838088081c4480080420902000000004030303033c3c1808181961e4c800c0cb0b06000606585810103030c3c080018186160c0c0804e0d38424646183942102210814000018186060c040804a0d0600040250496210221281418301889c1604180c4460b000c06223018601022128140808100841a0400080420900000402100820102012814e1191918e0e300c888460520400402100800000000000 45 35184372088832 i
private def g7GetW (w : Nat) : Nat := evalNat w fun w => (cond (Nat.ble 1 w) 0xfd010101010101f0040404040403c00010101010131060020148441c0000010101033404003034c4ccd01000805211130040020148440c0000000101004010103430c3c1004000d0c30b1f0140404040603c04010101018070100004040600c040000010183c434042412824b10c010904a090416210261281404041c044041e000107011010384c050008052190401060351182c5809040905a051c064142612814c50100080421111004002010844040000000001003030303037c7c0c0c040c0db1f13034003036c6c0c0c000c0db1b03010103034c7c 0x3010003034c6c0c0c0c0805e1d13014003034c6c4c01000c0d313344141024108340c00000c0d31301010103030c7c0404000c0c31b01000003030c4c0c0c040805a1d030300020168643070858d8c307011c2123230c5c0070848c8c307304343020138344c0d000805a192c41064351182cd105000904209244100024108240000000c0c3032340060311584c0c0404080521d030100020148640c00000805211030201020168545059840984a05295621422128545819040985a0503102002014844d90504090520d36414002414824990400090520916014002414824580504090520d0303060311786c0c04180c4561b0300060311584c0404180c4461b0100060311184c0c18040885a152040060311180c0000180c446030603060351782c1804180d4560b2641060351582c1808040905a05060100024148243018050984a05010101020108740404000804219010000020108440000000804201060c03226158140408040804a15000201020128141008040904a051c1c6363631c1c0c708c8c8d717011c2323231c5c00708c8c8c707031c2123234c5c5859840985a051c0c4362611814f109050904a051c024142412814b10c190d44e0b030c032221585404300c8884615000c03222118143008050904a05140241024128146019050884a0501102002010844004080080420100000000000000)
private def g7Get (i : Nat) : Nat := evalNat i fun i => Nat.mod (Nat.shiftRight (g7GetW (Nat.div i 75)) (Nat.mul 54 (Nat.mod i 75))) 18014398509481984
private def g8GetW (w : Nat) : Nat := evalNat w fun w => (cond (Nat.ble 3 w) (cond (Nat.ble 5 w) (cond (Nat.ble 6 w) 0xff01010101010100fc02020202020200f800040404040400f00000080808080b9001907454230294e0042800806221098008500100c4420700000000808080e701010006071918cc0202000c0e323121b60a00160a412330380800201c8c46c0d0300058390498e0200180c4662339c040400100c44233008080020188842600010004031108f0320a070b04a051980c0400100c4623c1482c182c12814 0x43801020020188840600000000010100cc0602000c0e33302008e1091d1862e0401010103830c7c08020200070618d8100400000e0c3132254ab10a150942a1801018781101078086882800582104810d905000b052091f80c040404040601f010080808080c01e020001010101801c04000002020302154ab10a110d42a0416014002c1482406020000000101811204708c8e8c71702008e1191d18e2e04031c2123a34c5c28063942474698b96699060209052293e41c0404140a4225c830080828148444079868084825049320c40820a05211264180004140a4227483808002814844084c82000582904850d907000b052090a0b00e00160a41201010107011010f80200020e022021700000041c044040e31ce4621b130cc4a303cc3c0424128242002030e022020f04c0442800806231098080c00100c47213010080020188c4ad00050205035028100404180e4461b0200800301c88c2629018201820128d42c000502050350291a0008040a06a05040e0120e120940a043c424142c1281440190c0284c25028f01a06020b05209160340804160a412041c024142c1281408021806454230a94a100a040906a0538c040400100844231008080020108842200010004021108d0320a050b04a051880c04001008462708c82814241281452290483048251290600408008042210080000000000040030303030303fcfc) (cond (Nat.ble 4 w) 0x30303010303ecfc260607000607d9d80c0c0c000c0fb3b018180808181e67e030301000303ccec060606060403f1e80c4c05000c0f33b1981c0400181e666130300800303cccc6061878604027068f0f30b070b04a053a40c0c08140843a030300000303cccc06020202060719f80c0404000c0e33b018080000181c666030303010201e8f4060606000403d1c8300c70868e8d317098080c00181c6761301008003038ccc062606800403d1c84c0002000c0e323304b4b308130b40a2016966102616814c12706800402d0c8f0720b070b04a053a40c0c0014084323424c18002c10824c9030200050210c80c0000000c0e323008080808181867e0101010003030cec0202000006061998040000000c0c323018180808100e47a030301000201c8e406060000040391880c0c08040807a3506018e11d1d1ae2e0c0c1c21e3e30c1c42033842464619b8300470868e8c31706000e10d1d1860e01011c2123230cdc02003842464619384c4c0f000807a391a1a60e00160841200001c2123230c1c686d838005829048a00e0c1a0c45e1b244180834188ac3601304343020138b40060868604027069720c72868e8d31710864e10b1b1864e130301800201c8e42606010004039188505807040b0520d1b0b40e00160e4122616814002c1c824d903020d072230d9b206001a0e446132640800341c88c26708c868142612814 0x2c0180068391184c5839048385825028804e0d000805a192a40864191508c2a7481808002810844a902010005021088d00606000a042192240800001408422448110200281084400000000060618194699060009052290b0300c00160e412230380060311d8cc4603000c062331988c0200180c46623098300c00120e45203010101020188f406020200040311c80c0400000806231018000000100c44246800c0322a1981406020402040351a80c0008040806a2506008e11d1d18e2e699696618261689428282dc205c25028105059840b84a05121360800160a412130310a00201c8c4936c82830482916926d90502090522924d320804120a45249960140824148a4932c02830482916858180a040b07a05130340800160e4121604028102c1a8143818050385825029823218050984a050b060340a170d40a160c028142c1a81487000402040351290e00300c88866250e0a0160c160940a619c824142412894a5180502848350280c0440800806231018008100100c4427681818102818874ed030300050310c95a040a040a06a153340c0800140c4325c810c83a2a11854ed030100050310895a0402000a062111b00c0c00140c43246810000028188448d02204005031089a61a08060905a250213208301e8ac1636018080028188442c020100050310895a0442800a062110b0088500140c4220406010603d1582c)) (cond (Nat.ble 1 w) (cond (Nat.ble 2 w) 0x1060106035158ac0c78848285835028041008040904a251b00c0c08140c43a16010181028188744c030200050310c8189904180f4760b018201008120d44a030303060311f8ec0606020c0623b1d8181804180f4760b018180030188ec6603010106031198ec0602000c062331980c0c18040887a350403008341a8ac16032040060311988c0600000c06233118040404180c4463b0080800301888c66010000060311188c060c04020483d1280c1804000907229020183008150b42a0c26410683d1582c104c820d06a2b058048100180c446231000400301888c06000000060311180c060c060c06a3f15808180c180d47e0b0183008301a8ec560c06010683d1582c000c060c06a2f058081804180d4760b0003008301a8ac16160102810281a8542c78858285835028401806180d4560b0193208301a8ec5601264106035158ac004c820c06a2b059261808060905a2504808100c100946a060002010281a8140c020000050310893204300e8a84615030081008140d42a46810c0322a198545239048384825128180440800a0621106060100e160940a060c060142e1a81408180c0285c25028003018050984a0502060100a160940a01010101020108f402020200040211c8040400000804231008000000100844209060c03a2615894180618074542b0a8201008060904a050000000001008402062c430643d1b82c 0x60c020142c1a8140c0c180645c3b0282404300e8884635030006019150cc0a08010c03a221185402020402040251a8040008040804a25000001008100940a48810c03a221185404020402040350a8247009070904a2506008601d1508c2a06030c0322a1d8540c021806454330a8187009050b06a05010201008120d40a0004020102412814383839c7c7c638388c0e708c8c8f7371180ce119191ce6e5c811ca3a3a31c5cb9003947474638387000728e8e8c70701818e119191ee6e03011c2323239cdc06003846464739388c0e70848c8f33700808e1191918e6e41801c2323231c9c020038464646393858585b840b87a0521408e119191ce2e02011c2323239c5cb90639474746b8b90200708c8c8c70700000e1191918e0e141616e102e1681406063842464799b8040c70848c8d33700018e109191a62e0416166102e168140c2c2cc205c3d0287070330f8b84605010b0b308130f40a00161661026168143838058385825028305859860b85a0530c64300a130944a40b043430201383487788482848351290e7009050906a251181c6019110ec6a23018c03222198d438001907454230290e3008050906a250b0a01608160d40a161806c142a1a814c32d2cc204c2d128a0b30c1b0d44e0b0a0a01608160940a21169661026168940258860c86a27158909b04180f4560b2e418641d150ac2a419c024142412894) 0x408c020142412814837884828482512902f109050904a05214e0120a120d40a003c4241424128148138048284825028007009050904a05008a01208120944a2c2cc306c3d1382c0658860c86a3715808b10c190d46e0b0016218321a89c1654830c8322a15854022c2cc204c2d1287004320e8a84615030e0621b170cc0a290c8601c26128942c38058285835029063008050904a2524c30601d130ac4a1c030c83a2a15854060618064443b1a80c04300c8886635018006019110cc4a01010c03222118d402001806444231280c3008050906a252040060191108c0a00000c0322211814420718064442b1a8043008050904a2500060100a120940a180c0281c241281406280482048351288806300c88866153140c6019110cc2a021402410241a8140028048204825028480442800806211018c0320a110d44a182641868351582c7059870d86a2705844b10e190d44e2b081621c321a89c1670838c83222158541028048304825028245009060904a25304e4120a120940a508c028142412814704d830d06a2b058186019050a86a05008c0320a110944a0018064142212814201805028482502942100a040904a0500808810010084620100102002010884000020400402100808044080080621131ce4e31b1b1ce4e231c8c43626198946019050284825028a05209060904a0520400810010084020000000000000000))
private def g8Get (i : Nat) : Nat := evalNat i fun i => Nat.mod (Nat.shiftRight (g8GetW (Nat.div i 65)) (Nat.mul 63 (Nat.mod i 65))) 9223372036854775808
private lemma sym1_ok : ((List.range 1).all fun i => isSymLoopless 1 (g1Get i)) = true := by decide +kernel
private lemma sym2_ok : ((List.range 2).all fun i => isSymLoopless 2 (g2Get i)) = true := by decide +kernel
private lemma sym3_ok : ((List.range 3).all fun i => isSymLoopless 3 (g3Get i)) = true := by decide +kernel
private lemma sym4_ok : ((List.range 7).all fun i => isSymLoopless 4 (g4Get i)) = true := by decide +kernel
private lemma sym5_ok : ((List.range 14).all fun i => isSymLoopless 5 (g5Get i)) = true := by decide +kernel
private lemma sym6_ok : ((List.range 38).all fun i => isSymLoopless 6 (g6Get i)) = true := by decide +kernel
private lemma sym7_ok : ((List.range 107).all fun i => isSymLoopless 7 (g7Get i)) = true := by decide +kernel
private lemma sym8_ok : ((List.range 410).all fun i => isSymLoopless 8 (g8Get i)) = true := by decide +kernel
private def wit2Code (i : Nat) : Nat := tb 0x2003000 13 8192 i
private def wit2Off (_i : Nat) : Nat := 0
private def wit3Code (i : Nat) : Nat := tb 0x280084404a00188014080620031000 17 131072 i
private def wit3Off (i : Nat) : Nat := tb 0x20 3 8 i
private def wit4Code (i : Nat) : Nat := tb 0x99006d1002982049900499005c14048b005d1004d10010b40599003d1006c2205ca005c8403d1005d0203d1003d1000 20 1048576 i
private def wit4Off (i : Nat) : Nat := tb 0xe80 4 16 i
private def wit5Code (i : Nat) : Nat := tb 0x71100d44460708c60628460670840a44460671020a71100a71100c68880a6a100c44380628460408c60430260251900571020971100971100b3026066a100a8d100306340451900671100406260a6a100981160a80a60981160968c00b8d100a4c88028ca00931a0018d100951900108c60b7110088434078426068434068d10078d02068d10068d100584340485300488860281a2048c14028d10048982028d10028d10018d100d81a20c85a00c84340b89900c88320b88b00b8886088d100c8c220b8ca00b8c84088d100b8d02088d10088d1000 24 16777216 i
private def wit5Off (i : Nat) : Nat := tb 0x3ed2c819400 6 64 i
private def wit6CodeW (w : Nat) : Nat := evalNat w fun w => (cond (Nat.ble 1 w) 0x95a204ad116061846c0bb28581721ab028d11605d066c0a22c58149510c3e991605d846c0a3285814959083ed11605256810fcad101f95a20491a2287e3a88122644a17458b0248336049162c0710d5812298b01c13360391a1c03a6458150d1b0265a1604e56420f264581395a043d2b4407a5688119a1a81b8d1143d132287a354811b444a142c2941c1952839942c023444a13298b01a1336034aa1c032644a132d0b01a1a36034ba1403356100f95a043b2b44076568810a3438148ea203e991602cd09c052a0b80a0a9701c1a3605a264506176202086b40449d840822ac81158d101b8ea203c88ae080aa1c09c29d0228d5203ca322829942c042b1900908d8c1a9ca4080b52804068d82286b4034d58404e2ac80682ab81e 0x11d44076868c0fd05a81ea13303d422e076868c0f50ca81da1a303b1a34086c6880fb508a07b0b403ccc4281ac4c80f3508a06b11603a8d8c016c6880f2708a06b19403acd88016c6880eb5610050d1b0432b44066c68801951d0112e2a0232b44058c6a808bb11016563202d634406256810bcad101795a202b634404438a90e051d21c75420161d508304a5a0b5899020b1a2041634405dab080958d101495a2027610d059982a06230560cb1a202c5c5403038a9061754010b08682b610984ec21a09d8d1015b1a0427634404ec68807d8d101c9510c192b0503256881158d10024e52014558c021a941050762208b1a20252a6083a5688074ad100da888c174a7002eb44405522340bb014c15446882eb80a0558d100ba9c0415634402ac68804d85300ca8c60116344032c6880854e100895a2035614c022c298075853004b1a2010ab8406ac6880758d1004b1a200f2b4401ac21a115853022b110c35606888ac60a0d58d1022b130435634406ac68800d84340db0a601b622181ac0d106d8c1406b1a201b626081ac6880358d1005b1a204b446889298d0125223423aa32049508c88ea31811d444621ae22049588888eb31011d644421ad420475a10886b46010d688819b1a2049606888ec2d011d843421b132047620c886c45810d888619b1a20476308886c65010d8c8419b1a20436340866c6880cd8d1000)
private def wit6Code (i : Nat) : Nat := evalNat i fun i => Nat.mod (Nat.shiftRight (wit6CodeW (Nat.div i 151)) (Nat.mul 27 (Nat.mod i 151))) 134217728
private def wit6Off (i : Nat) : Nat := tb 0xdac8b4a6967e7367594c41322000 8 256 i
private def wit7CodeW (w : Nat) : Nat := evalNat w fun w => (cond (Nat.ble 4 w) (cond (Nat.ble 6 w) (cond (Nat.ble 7 w) 0xba3441aa3446a4f8c23a93a3286a4e8435a92e3446a4e8833a92e22c6a4b4447a9122646a4e8c23a92e3286a4b6445a9123446a4b6843a911a306a44b9a2217da846a4e7023a92dc286a4b8435a911c446a4b8833a91222c6a44ba22197d4646a4b8c23a9123286a44ba32117e3446a44ba34097ee8d105f 0xba3441a6c688c5fb33441a5a845c4e68c1a925a10ea4968c1a9059116a496541a905850ea4168c1a8d5111ea4945c1a905070ea414cc1a8d48716a412d41a8d4350ea3568e12869a846a4c6223a9299886a4a2235a90da846a4a4233a90d18c6a43ba2219793846a4a6223a90d9886a43ba321179a846a43ba34097ae8d105eba3441a11c23a58b1a2317ab888c5eb1e441a14645c4b46077105085dc4150b1a8c8889dc413131a8c844cea3250b1a8554645c4a45c1a901070ea4045c1a8d08716a4029c1a8d0270ea3445e128653845c4a4631a90108cea404631a8d088d6a402a31a8d028cea344660e8654646a4511a3a908c686a42ba3211754646a42ba340976e8d105dba34419ae84345bba2218b2e8c142cba34419214ee01609c3a8da15ab01b2d41a8da07aa21b9ab440f1d888c5956307166e8d10678c62a81e23ab055ba2218aa31aa255ba3050aae8d103bba26095ae8d1056ba34418e3a88c584708e95d9c22a57b1a231761c1aa57ae223176a8c8c5db1ac419a3445c44318570d44655c35858570563445c43310770d0445dc3450b1a8522645c43318570d04655c3470a1a8523445c422d41a8cc350ea332d612861a845c432e0570d03855c348ca1a851c445c423131a8cc44cea333160e8614645c4231a1a8cc468ea3331e0a86235a9037ba340972e8d105cba344189994641e2ec580785716253) (cond (Nat.ble 5 w) 0x131ad0da179503e4ec230bc299d25b88e15966b38443e0656b0bd0b8c65b573840da87942591662d12019ab43b9a90d1854b990484ee840eee8d1061b3344181a384a44b334417da846a286621a89da846a27470728953846a2767052895ac0ca250d6328d4388ea4dad4230b418d6a48acc430b028cea48ad4230b222c6a61a8e8c190388ea48a9c230b23286a61ace881923446a61ad684191a074a58b3344179a234a6145e1290ea2e6064b1e441793065c2750b1a88cc4c6a23099970753846a262f0528913c0ca2409e328d0388dc48ad4230a428cea3bacc430a818d6a3bad4230a828cea56a8e8c148388ea47a9c230acc7aa060ace8818d47a9060ad68418deb11057b3344174b528c61650d29811634a602d61290ab310c56a8b9818eb2a6063b1ac4175ab08c258ca1a875ab08c248531a8713b08c2485a1a871ad610210d1d60ce3445c612e2b80743855c562e2b804dc571060313b807028cea63a8e8c145477106031ab8070388ea63ace8814635a9042ad6840cc16b4a5db334417117a0a0e970688c25c53030b334416c33aa80eb32218c2ccc14309710d16ee8d100ca8e8c07a95a302fac68887a87a222f9a90d03231a942f88ea18beccd105a88d78195a38586154b98082968681fa991a07c2a5cc544cd9807cb5660554cd98154278d856a8e0e187206b85854b9807cd4e605554b981542b8b856 0x15a3a19654c8c5435e88186539a05655e841865599056d634416358d1057991ac16698b062a993a4166e8c1439ae2c08aae8d105288dc186d6843a59856ac016277021b6755008968c1a598d6a401464e9839ace500b94235605054d58aa646b013518d4814333542e0d4d48aa64e90131938694ae8d1051c234697f031aa5ec146697b0463a5dc1c4697b0662a5dc1a86977068ca5cc234697b085aa5dc2266977088ba5cc234697708caa5cc2346972c68e062d634417e3548c1ad4c6817a3350c19d546417a3548c19d518c1762358c18d5c4417a2748c19d59881763350c18d5a841763548c18d5a30171a3ac017d6344179a948c19d6168175c350c18d6264175c548c18d622c17223ab017d63441754748c18d632817233aa017d634417235a901711a3a98ae8d1050b310d0496b190117ac44045dc4283f9ab440465c4263f9710d0feccd104dba344046cc4263fb310d0fe5cd104daf1110fddd1104d5746413758d104fb334093accd104eb33441321ad60115a564039e95100ea1e508c26ad1010855780fa175603eb3344122e8d100e62e508c10b9c230af2840a0579422d86b580f9cd510485356412358d104ead684126e8d104bb334412a3c42a108f10a8fa2c43a3eba344194b8ae0092b5700e8bd5403a7a10a8fe9716030a1c588c1d38443121c57035113563c644d50f2e8d104dba340922e8d1048)) (cond (Nat.ble 2 w) (cond (Nat.ble 3 w) 0xba34411e1ad0c10acc19036a30660d74c190c66ad100f855780f6175603db334411da306a0dacc190c6a306631d6344134d71602d15c588b4d79404686b580f5cd510475356411f58d104cba34092ae8d104aba344116b38443f6298b0c10a63c30ae2c0880571620b9ab440f8395625b0a57896dcca90270e6548b2e8d103e0ec5896c2b1e25b7728409c3b9422c1662d1975899061d634418758d104b6ae8410758d1044b334410e0ad1c3e74c190bd530662f7152307c475620a9ab440f4395625a0a578969cca90260e6548acb52e03cacc19166a306659d6344120d7160290ec588b03b9423912e2d11f5899060d634418358d104a6a6a410358d1043ba3441091760c0eb3221836ccc140dd63440f2cc4340cb32218beccc142fb33440ee5c4340c972218be5cc142f973440eee8d1008a9cc409caba3029ad4c089c3ba2229d6344126cc98241b3344106ccd1040873540461cd0a0eccd110ff08d1a3e3350d044cd4260e3350d03abca1009a1e5083758d103fc8d118fb334443ed6344039ab8180dd63440fb58d103d9a90d0c6999300a9ab050c6b99100aba34411accd1039ba14c0c61b8340aba3440c66ac14468ee0502a5cc143946e0e0281993a0aba14c0113b8180a573060e43991a0aba3440104cd1a39b33440e3584346574c191515306654d6344194d71605415c58950d716004d290d11d994642b 0x465198af4ad10472e5580ac395622b2e6540e3584344766c190ad1b0662bd634411cbb1602b0ec588acbb94038d610d1175842642d610d10b58d1045d634090b58d1042d63440dee853030b0ac18be5cc143157306166a33062fb32219525cc1459b334415a14ee0085ab8401e357021f0e54702ae4e10230d6b08aa6ad100789dc4096cc8861dba34408c39aa22ad6344106e8d1032ba3440d6ccd1034d634416e52b0659943c5166ccd1067d634416ae88862bba3050aeccd10638556301e2771055313b8016357025511ab881758d103b29cb80a8352e22aba3440ba6ad100651dc4090a9ab01c715c089039aa21cd6344102e898234ba3440d2e8d1033d63440c2e85300bba3440b6ccd102c81dc50eae463053d634403758d1031b93840bf54e1059ba14c14e3475008ba14c02ae8d102fd634416635a821fba344152e8d1029b33440af54e02092f2b007b58d1009ba0298e83d2a21eba3440d8dc9c01ed5380882e68881f17468879e951036d6344082e70141fd63440a2e4e0227ba34409ee8d1026d4a700796760216d63440e9ac44a53d63440793d01a53766050593d01a1bd4a7007f529c02746e7008c53a3436d4a7015758d101fd634415758d102772e4408f58d1025ba3440935444636d4a700d8aae0c1bd488d0d88b1ac1bd44688d84ad1c1bd63440da3a88c1b4ec0706f58d1022d511189b529c026) (cond (Nat.ble 1 w) 0xd5a220935223426d6029893511a226d5c0509358d1026d538089358d1024d63440872728253c9ca086f272822fb322182accd1029b33440ab58d1053d634400f58d102f4f506029ca32207598b081758d101b9714c01ee8530054f4a08a53d2822ad634408ee8d101d59ca0876ccd101cd614c0b72a63029d63440b758d1046cab840a454e1c39d294c0a6c2b061dd2b440a458d1c39b1ac087444f1a52d614c0a652b061dd63440a44ad1c3995ac087454f185254cc18775853035ba14c055573021d163c514b58d1035ba34405758d101ab3344067585302cca1ac0ab58d102cd63440e728e902aacc580bb585302bca1ac07358d102bd63440e328e901cb3344147585302ad614c15a52b0613d63440a9332e02ed634415a56b02131538714ae8d1002d614c07358530349a94c05358d101c533a414758d10349ab4405358d1019ba3440635843464d614c1935888652d606899358c1452d63441935898252d634414ab2a0c02d290d18f4a53063d2a219474a1a263d2b051474ad1063d2a609474ad10519ab440075843463d614c18f5888651d606898f58c1451d634418f5898251d6344146e8d1001d610d0cf5853033d6221863581a233d630506358d1033d626086358d1018d634405f58d100bcac6082b395100acd5840174a9820ad2a609534a98204ce54401746a821dd1aa084f58d100ad538401758d1054 0xd634401354e101dd538404f58d1005d2a608774a98213d634407758d1013d63440cb4a98215d634405758d1014d290d04b08d5211c635404718d0a10d634404b2a44611ce9110473a42810d290d0474a42610d290d04358d1011d634084358d1010d634403f14e5016d290d03306a5208c53940231518a07d6344033222c608cc1b1023314a807d290d0235898216d282981f58d1016d290d01f58d1008d626081f58d1007d634401b4a43467d294c19f210d62ed286899f330542ed2b4419f211d22eccc540bb32a0a02d610d19f5853067c85318bb581a267ccd110bb58d1067c85708bb335402eccaa200b584342ed614c0bb5888602d60688bb58c1402d63440bb5898202d634400b58d1001d63441ab0b1a269c6c681a71163468cac641a72163268c8d8c1a3222c666cec441a73162268ccd881a3322c466cd5841a3342c266cd1b019b3445862d2b441a7415a268d0d681a3422b466d15641a3442b266d11ac19b4445662d1d441a3462a266d19a819b4645462d1aa419b4685262d1a3418b4688a50d63441a7511a268d4c681a35223466d54641a35423266d518c19b5444662d5c441a35622266d598819b5644462d5a8419b5684262d5a3018b5688850d63441a3581a266d616819b5843462d626419b5883262d622c18b5888650d634419b58c2262d632818b58c8450d634418b58d0250d634414358d1000)))
private def wit7Code (i : Nat) : Nat := evalNat i fun i => Nat.mod (Nat.shiftRight (wit7CodeW (Nat.div i 136)) (Nat.mul 30 (Nat.mod i 136))) 1073741824
private def wit7Off (i : Nat) : Nat := tb 0xedf95dc75bccf1fc16e9b26b8a8288962458c61f825f376dc66d9a16156e551414c11d41cf235cb92547c1b45b10000 10 1024 i
private def wit8CodeW (w : Nat) : Nat := evalNat w fun w => (cond (Nat.ble 17 w) (cond (Nat.ble 26 w) (cond (Nat.ble 30 w) (cond (Nat.ble 32 w) (cond (Nat.ble 33 w) (cond (Nat.ble 34 w) 0x6f6344666c688fa8b6308fd44b1943ea258435f506c688fa89620cfd41b1163ea0d4447f4dec4c8fa896308fd41b1943ea0d6445f4dec688fa835a10fd37ad183e9bb4459f496b508fa895c08fd41ae143ea0d8435f4deb888fa83620cfd37b1163e9bc4457f496a8c8fa836308fd37b1943e9bc6455f496c688fa6f1a14fd258d1a3e92ef1a22dea3548fa891d08fd418e943ea0ca435f4de3a88fa832a0cfd3795163e9bd4447f4962ac8fa832b08fd3795943e9bd6445f4965688fa6f5a10fd25ad183e92ef5a225e9ab08fa82ec08fd3776143e9bd8435f495d888fa6f620cfd25b1163e92ef6221de958c8fa6f6308fd25b1943e92ef63215eac688fa4bbd8d037adec688bd6f634466358d11ef5af8d1198 0x8d5237a2468d1f4fe3429fa7f1a347d348c8abe9fc6551f4d230a9fa691a347d21888afe9fc45d1f4d220e9fa6913347d21843abe9a42d51f48606a9fa431a347cf3688b3e9fb4651f4d1a129fa68d4347d21644abe9a33151f48588a9fa42e2347cf3444afe9a231d1f48508e9fa42a3347cf3223abe9098d51f3cc46a9f9e71a3c5c8a8d523ea1462a3f5023350fa8108ad7d368d523ea0442b3f4da2358fa6c88b1fd2489d23ea0462a3f4da3350fa6cc8b17d248d523e9b342c3f491a360fa49bd6889796a523ea0382a3f4d9c350fa6d08ad7d2471523e9b442b3f4922358fa49bd88877951d23e9b462a3f4923350fa49bd8c85798d523e926f6340de77b1a22f3bd8d119768f166b2eb1a23de74ad11ef3aced11976ac237a0b4689bcd1a14cde68d5307d1e6455379a33541f4798aa1fa3cd5307cee4457379a235c1f4790ae1fa3c9d307cee22b8be8f17541f3b83aa1f9dcd5307c7c6ac237a034651f4cda129fa66d1947d20644abe99b2a51f4818529fa40d1947cf2444afe99a2e51f4810729fa4099947cf221cabe9016a51f3c83529f9e4d19c5c896a5237a0346c1f4cda161fa66d1b07d206458be99b2ac1f4818561fa40d1b07cf24458fe99a2ec1f4810761fa4099b07cf221d8be9016ac1f3c83561f9e4d1bc4c896ac23e9c31623f4d59b10fa6a458d7d236ac23e9aa1633f48d1b18fa47bd888778) 0x4ec23e9ab1623f48d9b10fa47bd8c85786ac23e91ef6340de37b1a22f1bd8d11969f5688b0dc62e1d9ee11f2acfbb2a0ac5781be2b3ef6221b177b18298bbd8d1194b18e563c851ddcbbe15731c405c5770ef81dc8f1014eef040dc2aee2a8a0777354dd9505624a53dc3be2af722074c4f71548eadc181d11adcd52cf9a20a3ba15c2e7dd9aa073eecaa257c8af29c4088af7954dec44362306ade5537b182989bd8d10e7dec4c1afef634457f7b1a232751e23d604cf166b22878af59358d11ef0a9e23d64d2b447bc676223de358fa232cac646f3746c0f790a1617bc855303dddc4589ef213540f7770aa17bbbaa858f8f0ac646f3646b1379021599bc813a60f9da456a6f202ea83e7687543f3b53a60f8f6ab846f3646c0f79021617bc814a58f9da4589ef2032a63e7689533f3b54a58f8f6ac646f35463a3e8fa11d3f47d18e8f9e244757d1f2a3a3e78851d3f3c518f8b910a3a46f364650f79021297bc815858f9da44a9ef2036263e768b133f3b55858f8f6a5646f3546b83e8fa15c3f47d1ae0f9e245717d1f2ab83e78855c3f3c51af899109d846f3546c63e8fa1633f47d1b18f9e2458d7d1f2ac63e7885633f3c51b387910ac647d2616347e911b1a1f48b7b190aeeac647d22dec681bbef63445df7b1a232563e42c66b1f2168c58b90f4637b1a23234b8b70827a983a4ead4c1da75d2be821b71717176) (cond (Nat.ble 31 w) 0xb838b9bb674c1d61a3347c86c8ce2bd1166715688b9e90b46b172ae2df8395736f78ce2ac7d660f90d91bc47a22cde22d1177c2168d62ec5c5bf0762e6def1bc458fa438b72b54478f442b23c5a21bd8d113ddec681c1ef634460f7b1a2321bd84356edec443676f630533b7b1a2317614f708015387e7bd313dc238d6a0f9ef446b728eb3e6889d9d5a83be46a9c3df3ab2a0ec5b18e563f889d3f3da52be611a63547cf6943f9146dde3444adeb111ef6b58c1f7bd3d688ca4ac72b1fc54e1f9ed615f308d35a83e7b581fc8a366f5a2256f4a88f7b5a560fbdebe344652c6395850ace43d5bdec44363bb382b56f7b18298fbd8d118edec4c1c3ef634461f7b1a23153ead116cb8c5c3bddc23e55ef4bda2329bd84356ddec44366ef63053375f1a231529598e7f1518f77b4353dc204d622dded056b72819f568895989ddc3e046aee5f1ab2a0ec4b18e563e87153f3d21a9ee11654747cf482b5b945dde34440614eee2eb03577375d3d688c2ca53dc1f854e1f9eb615f308c35a83e7ad81fc8a32cf9a221ef4a88f685a560fb46be34464e5639584f153f315adec443634747c8d6b7b18298dbd8d110bdec4c1aeef63445777b1a231363c88f65aa6647b2573223d91a3c59ac763c88f6488f15eb1c678ab58f58d11eef2bc88f64a8f11eb1d6788b58f4ad11eef61e1ad63cec447bbe56323ddf58d7232563446f25 0x3630b7798b195bbcec2c2dcf963446f243620f7790b117bbcaa303dcf762646f243630b7790b195bbcab302dcf763446f2335a137788ad19bbc5aa60f8f55a846f2435c0b7790ae15bbcac2c2dcf75c446f233620f7788b117bbc62a58f8f554646f233630b7788b195bbc63a50f8f563446f2231aa3e7808d53f3c0c6b8b90f1aa46f2431d0b77908e95bbca52c2dcf71d446f2332a0f77889517bbc6a858f8f515646f2332b0b77889595bbc6b850f8f52b446f2235a83e780ad43f3c0d6b8990ed5846f232ec0b77887615bbc6c650f8f4ec446f2236263e780b133f3c0d8b8790eac646f2236343e780b1a3f3c0d8f8590f635f10fadec681ba6f63445d37b1a2309599874bca5e8b84de15c5cb063370e9910bd5709a19cab9a9d6661d32297a2e13433b1735316739ac6585f584613ba11dc2159de36e0acef1b4dccf114683ba1e99285c63f6f77423a51615c5cd574f5a23040d99af8dc14af9b629bba43db073aa6f7af8d1182065cd7c6e0ac7cdb15ddc21ed83bd437b1ace5ac18367cd638d89fc2faacdd91314eef08866f634460759da23010539ae9a8b3a474d611d5c9ce3370e9330bd5709919cab9a953066ba7252d7c3048cb9f09819d8b9c6d50e1dd444bce69eb617d61174f4a4770052f78db6a338ced13323d5820e6a7a4c2a741de3738a91d3984757351d19e2a8b83666bb8109b9aedaa6ee90f5)) (cond (Nat.ble 28 w) (cond (Nat.ble 29 w) 0xc1cea9b414f4bc4ac19735df151d0777b60d9ba95a73523be30762e6f783bd437c1a5e5a98032fcd42efd086b00acdd91304e6f4885ef63446035f1a22ff1a3c5d25d7c688bd46a91f2ea3350f9731aa47cb988d63e5b44e91f2e63350f96d1aa47cb668f12e5835291f2e5c350f96ce2a47cb688f0ee5828e91f2da33c2b9611ae0dcb011ae6e7988ea3f50f46a91da701ad7d3ed19a876940ab3f4fb46a91da411b1fd31d11ac76740ea3f4fb44e91da419b17d31d19a876706ac3f4c746a91d9d5a307d81cd1f60c5b12a3f4fb35291da421ad7d31ce1a876708ab3f4c738a91d9d622c7d81d11f58c588ea3f4c728e91d9d63287d81d19f50c5d8d11f60746bd23171a07dd65d7c688bcc688f7605a338ba499a32f18bd67688bcb501bbae5aa60f968cd507cb461437756a35c1f2d1070ddd5a438aeead0e2a7e4bb5291f2dd9950f96ad4a47cb54670ee57a7291f2d599c2b95ed4e0dcaf0d4e6e79312a3bcfb46a91d7ec2b0fd2fd19a8766306c5f4bf46a91d981ab0fd0cd11ac763a06c7f4bf44e91d9813b0fd0cd19a876382ec5f43346a91d8e1ab0fd5ecd1f60a7072a3f4f335291da00cad7d30ce1a8766852b3f4c338a91d9b518c7d80d11f58c5072a3f4c328e91d9b59887d80d19f50c556a11f60346bd2314e207dd64d7c688bc54788f5f622c7bb00d183dd80463e2e91e88d63e1f3465e315a22ef18a 0xd63e88bc28c1bbad95858f95a6c4c7cadaa163e49a8c1bbad552e0f9586a707cac0d43774b2701bbad55318f9586a8c7cac1133774b28e91f2c4c7c2b95ca3e0dcae0a3e6e7888ea3bcc746a91d7c14a5ef0c56163e5d832a7bc30d898f9762c4cfcda56163e6008ea3bcc344e91d7a13b0fd0bd19a876302ec5f42f46a91d8c13b0fd5dcd1f60a6872a3bcc335291d7a14acfd0bce1a8763032b5f42f38a91d8c14acfd5dd11f58a688ea3f4bb28e91d966c7f217fd19f50c4ab1fc45ff46bd23131fd51163d7c688bb98d5c3e04c6ae1f0062770f8085a1eebf96a5c3e019887bafe8c63dd7f31ae2e9168cd43d7b446b1ebba3350f5dcd1978c4e70d43d77445de313a32af189d635c8bbc6b523ac2c2c2dd2f1ad48eafaa163e4b44f523abeb850f92d1ad48eaea5a83e4ab53523abec650f92ce2d48eaea6263e4aa8f523aba98d0f92b1afa90a611a3f57858d11be04caf21d2e23a56f5e85d5b83958d11be00a95ee12c22a5ef5d4657b838d8991be00b956e12c23a56f5d6655b838cad6e45fcd6a6e12a1ab0fd89cd1f60a656a11be00c756e12c1ca56f5d85d5b838bb16e45fcd89ee12a22acfd89d11f58a62b1ee45fcd8d6e12a23a8fd89d19f50a658d7c448b46bd21e00c6bdd77d7c688ba445fa316eef0345cb778530e5d7c688b740cfcacca6a570efd350f957efac688b0c0cfcadc75f110edfaf8c156f) (cond (Nat.ble 27 w) 0xfac688b6685563b3e52be0d558c4ef188943f8a55611abce22560ee863631f14dcb11f836e1c9fb059f4f5a232b295f06c8c54f58c6ca1fc5323073d471b615d8c4dbbc0d171dde14c38f5f1a22db11778d71c5397884e0d4bcc24e4e5e2cf117e8c5abbc0d1725de14c39359da22db033bab71ac19ba84d444ddc25d066eacf033f2a5ad7c443726be305392e9c86adba1558e32991f5854e313bc37a663d4553846af2deb18c57195701dd37aa846edbdaf8d116bd3d688264c8fac267153d61c1331ea299c1cf517059f10d132b13e29c1519f06e0d7c688b56f63445fae33a63102f8d1d13d67688b3c073bd24ae8d70460227ee2dd131e9d4a5c674c52d898af553739d10db51ea0f6f44c7b8d9a83374e13af85315557e7087ceb3b445ed0cef320d6623a6d6dec6882cef63443a6ccc74497433f44e7446f5ca9ace1f43675f0a62a353d382e357e60cb4e8d7a0a72ef1a21bea3de82f8d67688b44c8d7c4f63475e307952e70a5d4b43c5c6a991e2e0654b9da3933670a378d43c61bca91e30c358d9eb92a39f183f5cc88bee54b9c28ee2d0f187726478c31562e7ae54ce9c308d6b4e2b6ab3a715b0abe74c3cc8d7c60fe72a22fb562e70a3d4b43c61ea991e30c654b9eb9933670c239ab38adaccd9c56c2cf9b30ff58d117dfac688b0654b9c308ea9ce2b6b52e715b0b5e5cc38d5a3e646654be2b2757e2181 0x9a9ed0af2d5f846066abb22bdf58d1165dec688b24c8d63e0e5473e31d952e70a4d4b43c506a991e280654b9d3d933670a0353d3855aa5e9c2ac358d9eaf1a3af18e951cf8c3e54b9c280b574e15699ba70ab1562e7ab8d5a33e0e6a991d3c1578f98e86e687ab835e5e63a2b991eae1578f987951ef0a54c8d7c641a3b8b301952e70a1d4b43c4fea991e27c654b9eb19336709f2f2b38ad278d9c5682cf9b2bb51dc3980f9035cb2654b9c27cdc9ce2b4ae2e715a0b5e5cae8d5a3e6426a991eb06bde2180971ed0aeaaf7846025cbb22bbf58d1164fac688b1ef614c5bf53170f1b778c158f5bc60dbde465e1e374bd10eb9778c157bd7c688c3ca53dc1d6235ee0e92b5b82a281dc8f3bb88ddc27140fea6a9623c3c7688d7b8a84ad6e0ace07723eadba8e90f481afa9baca53dc1d054e1fb19a52b874f7295b84e581fc8d52cf9a22219d888edf1aa7ccb4ebe34457e529ee2a12a3f315bd2f443abef63443d2077e46ebbd8d110cd3d6886d6f634457b5f1a22bb61c3a6aa58d707490a746ba4accfa210c8695f349bf111a54ef4a704451b9c1db62f99a2efbf380a644b9f441d04f5a3aa760e53d54de94e054addd80bbefc446a220eb1aedbdec6886427f406d4deb3828e99ae44b54de94e059ab8f703d91bbb81e8353e34f6075f1a7a6f634430efce02ab77e7014c3ce5e8855ef634456f5f1a22b57e8d1176))) (cond (Nat.ble 21 w) (cond (Nat.ble 23 w) (cond (Nat.ble 24 w) (cond (Nat.ble 25 w) 0xd67443c36f1aa0b25e9d116abbca982c9ba7443aaef63443477b1a22b9bd8d109ddd58c148eee5440bf76ac21b7bca98291b1a3f042ef2a60d23772a21b71aa372767bc2a8ab6f63440bf7a9c21b77e8d1056dec688256f53843877a9c21bfbd8d10db9531b93b5de14c55b7b1a21c3bd8d10dfb1af81616f2a60d677b1a213dbd8d11587d03ac29a7c1d637270ee2887778d10c15af7086beb3b4454cc0eee83083e75892948dd30c6b3a21a453f88b0929f0758dbbf429829ebd18c124795a388793f418d7ce51d10ee5d8b0b5b5f0a61b9a5e53092d7c2986db5c5c630531ee32a6aef1821dbbc68839adec60b5b59da22a5bd843569c6c5c363ef63055a77b1829ff9d8b82c7dec688a75508f9a387a8c79f3615f308faa31f14756541f2c87a9c39f3635f108f17a78c946aca83b2aa847cd022953e6f894af9845d518f8a0633c559502b53e2f895af8845c1d3c6df3467aa30b1523e68110abf37c5857cc22e2ac7c50359e22ca811abf17c58d7c422e8e9e32f9ab3d4185a8ce1e11054cf9d5eaf087981539c1c22159f166a855cf8d5eaf183981bd8d114adec688a6cea9cc5ee754e62eb3aaf117b9d5788be4eabc45d7466ae30b3aa73168c6c5c3634eabc45a37b1829fd9d8b82c6d7c688a6d88ee1a3579487af7623b868bb13dc146d67283aa179583af7627b828ba327ccbe44cddc242a847cd174153e775 0xb0af98425518f8a2d4668f9214353e375b1af884204cd9f6174f5a228f623b868c5e521eb45857cc086c4f70518e9f940a75e560eb458d7c40847a9e31fdab3d40d4aa11f3108354f9b1ace8e60e35463e2211599f26a0754f8b1ace9e20e22f4e1d4ddec688a67163475eb83635af3c2b19d79e11b1ebc70ec475e7866c5af1c3561d78e1a366bbf12b475e7886b5af1c4559d78e2235ebbf11d475e388cd5aefc46a9d77e2346eba7163475e78a635af1c5519d78e2a31ebbf15c475e38acc5aefc56a1d77e2b466ba7163475e38b0b5aefc5899d77e2c45eba7163475df8b195ae9c58d1d74d63478c27d63445eac6b11d15f1b1a179b19c8744fcac645e6c6b11d13f2363178b11cc7447cec445e6c4f11d13f3362178b19c87447cd5845e2c6b11d11f346c177ad1d0743fd2b445e6b5311d13f435a178ae1c87447d15645e2b8b11d11f446b177b11cc743fd1d445e2a8f11d11f466a177b19c8743fd1aa45dec6b11d0ff468d1748d1fa841fd63445e635711d13f531a1788e9c87447d54645e23ab11d11f5463177951cc743fd5c445e22af11d11f5662177959c8743fd5a845de56b11d0ff568c174ad1fa041fd63445e1ab311d11f585a177761c8743fd62645ddd8b11d0ff588b174b11f9841fd63445dd58f11d0ff58ca174b19f9041fd63445d2c6be21062c68fd84dec688a36b390d1c32f6320df9fb1106f) 0x6beb083569eb441be2fab20d51fd5106a8f72158e6be3441beafa320d55fd1106aaf72148e59f3441aacdc84e3966e4351cd67688a1dde3441bf2f6320d59fb1106acef2148e69eb441ab4bc84e39a5e4351cba7688a1ebe3441ab59c84e39ace4351c9af688a1eaf911471ebe22286b5f19143fac688a2eb3b40d1359da2289aced1142d0d6b837e5e56419f3f2a20ced79a905cd3d6883729f5641a5cfaa20d2e15af11bd7c68833d5e664172bf3220b9857d42e6b3e68834d8567c46ec2f2e23774ed113ebbc68833e5e5641733f2a20b9467d42e6d3d68834e8557c46f42eae237aced113ed7c6882e31af50b990d7b85cdabea10ba1abea169e86b5c46f39ea227d94f5913efac688a26ad7844ff5f1a2283aced1140d2f21a3629790f3b1cbc859d8e5e42d1ab1f2167658f90b46ac5c87a35af8d113dacc1f21c2a60f991dd307c88e5afac107a438b724222c7bcb59162de5ad113eb3bacc1f2239abe7041cd7f2820f5f842d1cc6b8b873615c5cb9abc7889d548716f2da889f39dd644f94ef7b1a2287778d033ebbc6889f6be3444f3435a1cddab307463d5183b31bd4c1d1774bc868d6a7d5906873ea883439b90ac673460f4c77330745db9183b2ed78c1d3aacf9a20d166e42719b3721a8ceb3b444f2b460f8c7ab30745dd5183b2ee74c1d3ab4f5a20d1a5e42719d2f21a8cdd3b444f33460f4bbab3074ea) (cond (Nat.ble 22 w) 0xd5183b757d634450ceae2e1a6357172d33abea09ce8f915465e9ea2278b4f5913cfac688a16be340d035f1a2281af8d1138b0e6b83558567c172c2f2e0b985717250b0e6b834c5ee6416e3f7220b7839d52e594e6b834d5e66416ebf3220b783bd42e5b3e6883358567c462c2f2e231aced1131b0e6b82e31745c9410ba3e4a1ab8b82a5c2b8b91fcdeb4416d8d3aa5ca869dd2e5ce75485c8ce754b4aef1a20b6c6bd42e5435ee172e77a842e4677a85a561cd7118767c8898ab3e644c7eb1a22839abe1134dec6889beb3b444dac39a1cd373307458b9183b2c611d5c93ec39ae0d117b9905a8fdc882d60e754b92539ae0c373307459b9183b2cd78c1d3a6cf9a20c96159f117b0bcb88beb3b444c2b460f8b0c4d5724f426af927e71523ae308eae48337ad105a634ea97221a774b9339d5216e339d52d0ad183e2cdccc1d3a6e460edd3bd8d113e3738b85f8cec5cb48677a865361cd7117767c88982b3e644c3eb1a22819a9e9133dec6889b6be3444d722ec1ccface88663d6760a31b5f58418759c868af35e886589af60a2c6b3b4445b4bc868af74e88658ba760a2c697b4445b5f1a209d8abe30e2c1df11715d3b444becdc868aface88658d6760a2c59bb4445aef1a209d4ade30e2a1ef11716b3b444be6f5a209d0adeb0e281ef5171697b444bf5f1a2057aa7390b92b5f185fead4e0ae43d7c457ff58d113f 0xd674c19a6b3b444d359da2267633c2cec8bd788b8c7eac45c7073aa6df2f6b117294a7b8c14a5adc60b5f1a23074b8b70374cd83e21b46c1f10de8a91d79847572d7a438b72283547bc241ae2de139cea90f7c1cea97cd2e2dc1102bf3860c1df9430674afa08de35c5c38b0762e5cb5e3c44e9a438b796206cf9cad8367ca57f58d113e794f4897ef63444c75f1a22616323ad728f1a3a96458d1dcb1e328eb1f2be42c6495f2168bcab90f45f5f1a23214b8b70367a983a17ad4c1d8bddd085e3473aa0ec919d50f64e74c1d3623468f8669c347d0a6a1a3e8534459f4ef172ae1f3839572f9ccce2a9452e2dc0d4abf3820a5df9410577c2168ce2ec5c3930762e5c8f1bc44e8a438b72ad444f9c3eb227ca1fbd8d113cdec681986f63444c37b1a225d67c434eab8ce9820d9f3053aae73a2083bd8d1139d6768894b3ac43996c3b868a85eb10e6567d8b02fd8f705152cdd82a2b51dc3854b0ee1a6c54f706152add8322b63dc14d8b3760a9444770e95253b869b113dc1a548b760d8acaf7053625dd82a50a9dc38d8a0ce9e20d9f10d11957b831b0aeec1928a1ce8e20d9f30511859da3a53aced1127b0e687335ccc1d15ae460ecad9d30744ab0e687324ccd1d1566468ecaaf19474e894e687325ccc1d156e460ecaaf1b074e8b3e6882f58567c452c2f2e229aced112ead183e2b3d4c1d1296a60ec95f58d113d)) (cond (Nat.ble 19 w) (cond (Nat.ble 20 w) 0x3ab8b8688d5c5cb473a60e88d1a347c55ccca3a7464651dba3e95a2278739570d019cab9681ce75449eb460f8ab99b074e8c8d83b747d63444f0e762e1a033b172d039dea093d8735c451d9f2225cacf9912efac6889c6f6340cd77b1a226bbd8d1126d59e228e31a98bb990d4c7dcd9d508ea5c1d50f1fe9eb4446d8d0d5dca8686bee599d5c152419d5c8fb5f1a2236c6a62ee543531f72dce2e0a928ce2e47d67cd11180eccb9b705667cdb9d9d6216c1d9d62cebbc6888db1718bb950b8c7dcbab8b82a4c2b8b91f69eb444603d2ae6dc1695f36e7a75485b07a754b3b5f1a22301eb1736e0b58f9b73d7a842d83d7a859c359cb591fac4c8c0fd6344607eb1a226ed6be1121fac68892eb3b44493415a3e36c4c6aee242635f71671523a8f08eae47ba33c55196343577221a1afb92675705430675723c6b19788b3129cbb8d094e7dc75c588ea0a23cb91dd9f34445c3972e6da14b9f36d7675885a872f58b35aa66e22cc4c6aee342635f71e71523a8308eae477a7ad11170e6ab9b685357cdb5e9d5216a1cdd52cdc5a9788807ac5cda42d63e6d3f58d11313ab8b85f07ac5cb383d7a85fe26bcb590fac4c8c07d6344603eb1a226cd69e9120fac688926be34448ec19a3e30f53074e15a983b70d71623b0b1ae2e03f60cd1f1778ca3a702c651db823ab11d3f0579723a94668f8bbc6c1d3816360edc15c588e9f 0xa23cb91d59f3444503b32e6d41599f36a76758858876758b2e96b41e20f53074df5a983b6ffd634460ceae2e13c3571735cc6b8b81cc2d5dc43f3328ead191947768fa5688981ce55c2f439aae59a1cdd52fea5a9b887e66c1d5a32360eed1f58d113039d8b85e87745cb343bba85fc2cdcb52efac4c8bffd63445ffeb1a226ad59f111ffac68891ef634448a22f51cb9352b86589af60a2ead7b061656a670cb135e886569af60a2ccfab44443429de09d97ae104dc1ca8f27e0d7b0b8f4f5a209bace886e1c1cf5171eb3b44432c29ee09d57ce104da1cc8f27d0d7d0b8ecf9a209b74e886e1a1cf9171dd3b444326f5a204797ae102ad1abc151e0e5478f75e9c21681e5ec2ccd3d68815689de42d8c5bd617daf8d10b40f4f51667d63444d35f1a223daf8d1121d6768890445ea396e6a570cb3350f94599f568828c45ea396a6bd10cab35ec14559f568887e85563937189de097846af24bd6768873e9790d1335f110dc1af8c14e0d6768885d85663936989ee097446b724bba768873d9b90d132ef110dc1778c14e0ba768885e8556387969583d878c4ef02e7a544761e11abc8bb7b1a225e5672f0cc0f297966159fb03f74f5a2053947790b52b4f585ee715e0ad43d3d457bf58d1133d7c4c1906be3444835f1a223f66ed106dad68477599bb54474cdda1665abea101735f5302386b437badad48f27466ed5132) (cond (Nat.ble 18 w) 0x2d5e3496e87b5447743da1665f58d110ddc468d8d633d0d1ab19e84cb98cf4345cd5f50823ea1f50977eb1a2239ba34471bdd9a228def63444cb3578325bbd8d111adec6888cc2f2e28dcc7d6a224758d711d3aa8f8b81d5c5c5c357d4202c2e71732a33e6a89940cebd5fa0475eefd9abc1853a1ceb189cc7b541a634751cb1f58d111b6a1fa88b1de3543b319e84ee38cf43571d5f508226a1f50cb3eb1a2235f5899182fac688c16f634416f357830b3f58d1118dec6888bcccd0bbb21af2e08b2879732d15ccb9899d6343bb0c770e88a62b87645d5f5080ad19c5c950b570f25a9d3879136a9c3c89c21e5e915ad48f0a943997313a1ceb18acc7b541a343da14b5f3344519f8468d8b9d3d0d1a319e84cb58cf4345ad5f5081aea1f50957eb1a2233f2344717f99a228bef634416b357830abf58d1117fac6888a6be3440516ae72089715e30527aa9c1225c1f88949adec20c2ecc88e5956660f2cfd634414722ec1e65ace8872dd6760a96fd63444eee639519f67c88709b3e60a84eb3b444ae6639559f2fc8870997e60a84e97b444aee6395201aa739111c55f18856ad4e0c47077c461567cd1116fac4c1887d6344443eb1a221f11770f71977443964bbb054b3eb1a2257a5e43595d7c443c6ebe3056375f1a231d2b07e431b0af9818581fc88c0a7f58207631cac32bbc443845de305423eb1a2203a1558e1d 0x5a560f6462a563b59e9511d9183951ed6fac6888b629cbc38f06a5e5c7af8d10e7d3d6886ce51de43db5f110df19c5782f6d7c60a7c7d63444bf5f130619af8d110cd7c68885df888d11ea1ce8c877e80a647ac798a21ef634441f5f1a220c6e83a6165a0e6b0a197e0d188e1635ca72e23b41698529f29bc479505327e034a49fc44a9dab722321a7f1128befc446a257780a7116be80d4eddc88d446bde02886d7d01a2f17c68e836be3444165e0e69d331bd303b97878a74ccef440ef7b1a2253af8d10ffdec29889d847cd37b7b1a2227f58d1115b18f8a6f6acc5c5ac794a7a15291f35511e568e856f63444a2563e2aa3f28e917c508f9d6f406f4f1de037a7824a31f1adec99978b5c0ef471de077a3825598be0b2d59ea0654447ced46833a785d07a53c39898f8da8fd63445f2873a385d07ad1c39dec6887eebe3443fafd086b1f31bd3156bf460ac7ccef4455bdd182a51ab3170cabf421a744c6f4c0eafd1829d133bd103adec68893eb3b443fb7b0a631f29dc3556dec688c7fd63444a257b82aad733074cadec298744a770d0eb7b1a21d17e8c152795ee0a1d5d3b053fa23b876ad01bd3d5698de9809c4f706d596660f59503bd1d5699de88098acc5f32b5f1a21f711dc3a3a80de9e1d4de94c06e27b83474b4ec1afe81de8e1d4deb4406c59da39fdaf8d10fcfac21ac8bc688bd6563447eb3f58d1191)))) (cond (Nat.ble 8 w) (cond (Nat.ble 12 w) (cond (Nat.ble 14 w) (cond (Nat.ble 15 w) (cond (Nat.ble 16 w) 0x39d507ac8cea87d671ae2e039e6a43590731a3aac298d1dd63cd5a232066757158133ab9ac439d5c06fdd086b20ee30755857183bac7ba344640dce2e2b02e717358a738b80dfb310d4b99b30e9968d9876cbf666889717665c32c3b32e5965d9d60fcfac21ac83d4c1d5616a60eeb1f58d11903ab8b8ac0d5c5cd631ae2e037f4a4352e674a3a65a3a51db2fe95a225c5e9570cb0f4ab96597a7543f3eb086a5cceb074cb47583b65fd63444b8bd62e1961eb172cb2f5ea07e7d610d49beb084e45f5843522fac688937d6340c8beb1a2245f58d10faafa2262252fad0322bf015889bd80a706a1f991646f63446319abe805afd444caa2eafa0493167c88b4bd38aa08fd80acaa0ecf914957e64444b47511db993b01edc6479956e94ec1f0c1fa8899455fc8889c11d47e186f6029c0dfb0159455fd0149cdec6887bef5380bdb7b1a21edbd8d10f5dec298736ea98c38acdd829d4aeec18e9de5298716b0ae1b865dd829d2344e9f69dec29871694ae1b86cdd829d2354e1f69ca99c370ebe14c5646b1a3ed3aced115eb0a7b815d463dc0aac6b7057143991e4155cdc15020ee878eec29ee05517ce902895adc15040ee478ef58d7055a1c5f52c794a7b81555f3840a2c6b7054143991e3bd2b5c1568757d0b1ecf9a2051627b90b0d7c2984be55ce0ab43b3e458ff58d1121d7c688776f63443cf59da21e5bd8530e5 0xdd435871cb83e53a75662e1cfbd8530e4d4c5c3705de3053a16f1836d1bd8530e3d295c36fe4ccbc39f59da22bf919786e0d2f443ac5de3055a359da22bb61598e2aa627b8134ad6e0b0e87323c5d356b82ab423bb9205853dc0a54f9d204f2b5b829f81dc8f1d6ea3a42b038bea58c8caf7026953dc8add313dc08a64ef0557446b7240fac68886695ae0aec3aa6e58faf8d10d5b3e68813d51ee42bf4bd10d2dbd8d10ac0e5f91637d63444834f5a21dbbd8d10f2d7c68878fd63445bbeb1306d3f58d1169d59507affd2b445b6e3170ed1708f9568d2f688c9fd63445b663570ed130af9568d67688c9fd63445ab7b110d97bd8c14cbd67688c4d856638a159983eb74a998e22766447add0e64788beb1a231c5d5371570ab9b9abeaca8386ac2b31c4f547b915a86a7b810d716e0d6a0ad6e443f4ad110b2a3bb8630715dcb1b4f5a21a929598e278abdc8ad5313dc0863ab706b5446b7221fac68885955cdc3183aa6e58daf8d10d4b3e688122b1ee42b8ab3e612aec5b82ae0ecf914afd634447f7b1305e3bd8d10f1dec688786f63441437563049fbb95104fddab0825ef2a6093f59d10c95bb95104bce74456fef634413f7a9c2097a5ec144acaf60c6fef634412f59d10dbfa5ec14dfdec6886d58566388eaf9c203d1fca821eddab081359f34407a54f72185bca9821fddca88136f1aa0ab778d505772fc9821e) 0xdea7081358d6e0b0b7b1a203fbd4e10addea7085def634409b7953055bbca982bbdec68856ef63442efeb1a223dbca982eedec688776f63443b59d1716e7719d312a2f788532eb3b4444f468fa06907af15007a15e80adce7440be27a83ca82f8d1d0aa0ce9e955de14c61859da3a27aced118f983bca83d8770d35f7b1a20bbf58d10eab1ee0a27fd53843a6a3b871af37ac1500bbc2986c54f70613feb1a21d3439d1c2fbbc688256be34442b59da21d1bd8d10eb67c585b9b5ccc2dc3ea9c22fce72b0b70fac688bf7d63445db59da22df133f0a5cd7c298286be34439b59da21ca446b7a16581f5c21d8d1dc10a83327e5557c630cfa0afa384cc0fad10f468fa09daf85304fb3e29867d067c9c2666bd057974e982c9d7c688716b3b44391ca571ae1ace8872a97768822eb3b444274bca619faf853188cbb94164eb3b44635a07eb031ba728230b1a3f0165de14c4093f858465aced11081a568f21ef6344126fd1a20b193f4184fce51d126e5d8b092f7b1a21b9a5e53094d7c2986f64fca0b8b27e505c6d59f029ad7c68870acfd8426359da21c07a7351673d39a8b30ed4d4d9b465715887a7741673d3ba0b30ed5d0d9b56571189f58d116bdec443656f630532b7b1a230ad43c5c204c43f5aa27073702da307d6a8d43c5c0bfa568873b317d410108fea481bb2a0a1a6a9e26102629fa5513a399816d1a3e954) (cond (Nat.ble 13 w) 0x6a9e2605fd634439d9abe8080857f4240dd95440d59f34409558f72150559f3090762dc1540767c8a40aeee81fbbd8982d5dec6886aef6344353eb1a21cd7785303fdec68869eb3b443499162f8c46c0f7453bf46882417ec431957d5c208a354e1f133507bc29dde14c35e7d5a208a358d1f13d635c164dd3b443e4c41ef4a737a530d7bf4688228d2b47c4f4ad7059335ed10f95bd3186bd8d1f80aeef0a6083957382c95af7087cd8d7c0ae35f1a21a3bd8d10bfd67688687d63443966f4a607dbd8d10d2d7c68867095a3f44a981ee9b93ead112dfac68889eea3a4427e51d22ce2c68fd11dd4358a9cfab444b3eb1a231fba8e918df94748bda303deb72568fc0eb37a53011dec68884fd634459e56be0544f5888f55b13f81476be3443177b0a62a7635c8c2a9bd2981def6344637eb1a22f72b5f02c3d3d688ae6f63443335f1a219bf58d116f9a95c3aafd63443e759da218bf58d10e49bd2981e6f634434359da219a2c29ef11a607ba6dcdeb444b0695a3e15ba8e91085589b9b3511ee5417750d62a53ead1055fac688746ea3a4383e51d22d08c0f7adbb13c0f3b112b5f04b7b1a22115313736695af8159bd295c55aa8c6e51faf8d10cadec298a958d1f80a66f4a6075bd8d10e0fac688b44ad7c0a7f4f5a22b1bd8d10bdd7c68865ea62e1d4e74ee051bf58d10e39af4431debe3443335f1a218e9c07eadc 0x81aa7e0cfd6344425463735bc58957cd989fc0d102701fab6e307ab81bf58d110889fc0dab46b8d4d422ec6a5173ead10dd95a3f03a4d7a2184227ee0615f58d11667295f04e3d6223d454afe0503af8d10c49f5688aa2729f809a6f4a6081bd8d10f8fac688bace9dc0aaf4f5a22ae9f948cbbd7c688635d0ae1b0674ee051df58d10e29af4431eebe3442ff59da2198e207ea5386e63a24dde34411627f034a91dc3a23289fc0d6f23731e12674ee041c9dc3c23251fc0d6f46b8d49da2ec6a51f3ead10529af4436b5fa3440cfeb1a221533bd109889fb817c2d7c21b5a568fc05537a5302e59df084c28fdc0be2c6be0541af8d109edec6885f6b3b442f75e888c70fe560237d7c0531c45f564189fd2a206fde951112bf27011bddda222f2fd1a206fee8d1112bbb80a5e6be3443df7a9c046faf6888bcdec6881bfd634444b5ee02979778d10f7cfd4445e6f5380a975ed111719fb014bc7bca887bef63442975ee02971f58d10bad7a7015cebe3442e75f1a216f4e4e0e375a9e2318dde02991d67e034a777701443c9f80d6e5f93808da97d681357e8d1044fac68888dddc053235f1a21ec9ee44a315bbb013ad7f40510dade035b9bd8d109b83568f60e7670520327e0351d4ee9c09abf2701525dda22282bfa02990ef9910f6dec68851dddc0530feb1a21739cbd10b4dec6885b6be3442d69c9c1c8991a23e30)) (cond (Nat.ble 10 w) (cond (Nat.ble 11 w) 0xa3468f22622c6b94b414a7c60c8b32eddbf27011ad2fad0266fd1a206bbd80a705a1f9914cebe3443d5a344dc60b5701ea246e8f83bb8295b8c311635dbb35688ea282e4f93bfd63443df47511d1d93b01e8edec6885953ba70266fc9c05437768889fa378d14cbbe6443d6fd1a21437770149ffac6885bef5380ad77b1a216bbd8d10b1ccd5c45e2c6b839d7eb1a220ec1caced7ca57c15e2133a7b5de9511cea84ce9e11bf14e04d2bdcc41fc6b1a3e0c0ea9cf53bf46884d09ab47d4dde8e80ff53f01c8dde94e04d2ddca41fc5d1a3e0c0dc9cf53dec6884d097347d4dee8d80ff93f01a8dde94e0617d4a702d93de9115a353e358cfa94e0adef634430beb1a22b7f58d10b66b7b0156fd63442c35f1a215f59cb88c854e7073a7d63444198a72f1ad54cf82c842ccf96b3b32239d10b33e4217e29c09957bd013f7d6344415af489aa57e8d10994fd80ea93ba7051faa7e039194ee9c09cfa94e07b23ab83a07eb1a220788b1af54b376884e68294fd53eb1a21ece6a88e81c9d80f46ef63442a2fc53813ff529c0b5475ee0560b8f8d3d7ea5382b57e8d109ffac688ad7d63442d5cd7a2159f58d10afdec688573c62e290f2ec58461ace8862f7e15a84e4c1de510f58570c9393f4182fc9fa0c6debe14c0c359d10db73b17229cd676887a55f3840753fa504e92a7b909ad6744339ced6a0a83e4e50556afd1821d 0xdec6880cb566e0a6b27e830e79ca3a27fc9fa0c40d9f3441d34bca60fface886817e5c88507d63442afeb1a2169af8d10adcbb94156eb3b442b0c75719ba84af9cdd32beb00804ece7374bb38c8210aaf8cdd0abf3108322ceb3761abbc020859de21033bab00518f2e2b75099f35ba667d501009e9cd6e97a715042159f15ba167e52106469d56ec397740410d3ba4206779500afaa223597d4a702cbead11151f52234b2fac053547d4468acbeae02951f58d10b2faa701547d63442a37b1a214ff544478cfa94e0c643957c53fea446b18ce16754ffa88d1c621a57cd3feb1a23186675714f0b3b39a7999d5c02bdc888debee29c0f5a56707467b888d3d691a35d19ee11a2f5a2668f467ba3443d6c7911d1953d01e8cf7468853fd5111bd7ea5381eb8aae0e8cfa911a7ae22c6ba33ea2345eb84ad1e8cfac6887ae8ea23a3327603d19f58d10a7faa22358fd4a702c7ead1115df52234b1fac053577d4468ac7eae0295df58d10b1faa701577d63442bbeb1a214daf4446177f09510b4f53c0859ef0155557e11a216bf380a41237383a76ef014d55778d109b97b446516f538085b5ed11155bd8d10820758d74ee0fca8a6def01554567c0a6aab3e6884debda2228b0be345377780a6a2f7380a52ebdc0528feb1a214bf58d10a4bbc68851fd63442869c235c2cb095f2149e94f00c29ddc0a4afc23442b77688836) (cond (Nat.ble 9 w) 0x46e70717d338cd2a6ef1a2135e5cd109cde94e00c2ddd80a49ade0353ad7c25291dec6885e35bc06b05eb3828ead7c25277a7711a54d9f34426beb1a2139f58d10a2fac68859fd63442e3eb1a2187f58d10a3fac688507d634430beb1a213f67053c16b3b4461bf52bc090fa95e0555d4af02bcea5781647d634403d6ee5205b2f233416ea57810c4bde050dfeb1a2086f7548831cd7225187d6344061afa034629ee0d830fac688557d63442a7eb1a2179f58d10c8fac6884df52bc0a6beb1a2135f58d1099dd58c16beed58435beb1a2193ace886d8f9ca884c3d3a22d477a9c21adbd4e114ffac6884c5d3a21d474bda213dbd8d1157dec68860d4c6e603b772a20e6fab3020dde54c13bd8d1f81db79530425bb9510817372a83ebd3a22a2f7b1a20e77a73020dfac68870e97b0507eb987445157634222dec68840d9b94c1f6e9d10d16abf302bed2f60a5dfd63442b77953052fbd8d1093dec6884b74e5c0d4e2ec6a6a9d39703529d3b814674e5c0e366a570ea3d39702f8d676886274e5c0b826bd10c75af8d10bdd67688637d634454e10f55c1bf58d118d898dcda8c770e8d4227f03417f58d11529f5688067d634438227f03474e5c3a2278bb1a910cde94c552568fc2a14c0f740bfac6887c273dc0b13eb1a21e8f5888e8ba9cc0f45ebe3442427d5a211966e530279bd29810a7e5c0af539ee058df58d10ac 0xd3d6884b29ddc0a5b5f1a212bf58d1104fac688297d634437739474524b0bdc349f74298185d3a609dd697b05adee853154a661d3492a3731d27eb1a2061ace88677566e436b7d6344553dd0a61b9a11eb419fac6886e64fd06046cdc344339762c210f742984769794c1d35f0a6103f58d108efac68846d9bb441d2ef1a2102b7b1834ffac688467d614c34fad4c617ff58d10d3fac6889cf5ab842fc6a9c3e53e6a530bff163585f79ab442fc6b1a3e53e2ce90be1a274f7ffba14c2ffd58c617dee8d10bf1a568f94fab3842f86a9c3dffecc530bed4ce984bfb33442f86b1a3dffab9d10971627cea77d614c2ffe54c617df58d10bf16668f94fcab842f85c9c3dfff4a530beb8ce984bfd2b442f85d1a3dff739d10971a27cda77d614c2fa637a612ff58d10be13568f7fccef4425c6a9f329cb1be3097fac29879ebe14c1f1677c212e358f954efac68879ebe3441f3eb1a2115aced1089fac2986975a1ac333eb1a21a5f58d1129eb47486675a3a43f7eb0a61a1d686b0bdfac688687d634449fad1d217a344e9efef7429866636263aefdd1a2199ee8d10fdcec4475deacc5c357dd0a617ba52b8696f746885e8d2b47bfb4ad7052c254f9d4dfac2986653a263aefeb1a2199f58d10fdaf44475ddccc5c357eb0a617b662b8696fac6885e8b3347bfaccd7052c264f9b4d474ac75dfd614c57b4a570ce49e948ebb))) (cond (Nat.ble 4 w) (cond (Nat.ble 6 w) (cond (Nat.ble 7 w) 0x5999786afd634457b4ad704e4354e1f4ed7c68804a98de1a5beb0a61e5a7a5307b533bc14b09abe5537eb1a21e5a7ad107bfac68844ebe344223eb0a619dd58730c7fac688677d63443ffab1e218fab2a0ed5fa529866f529cc31be95a219bf4ad10feea57886368cd5c353eb0a619bd58730c6fac68866fd63443fbab1e218dab3170d4fac29865f561cc257eb1a2197f58d10fceac7884aeb3b44533eb0a618ff5853187a744c7607d634431d56741dabf58d1187af4447607d634452ae662e00df4a530c6fa5298aecb8ae19c7e95a218ca33770d4fa5688aecb9ae09c44c9d3e9ba7ad1008fac298637d614c576cc570ce3f58d10c65599b86a7d6344576ccd704e22e4e1f4dd7c688047d614c257eb0a61e367c5307afac6884aab3bc4533eb1a21e367cd107afac688446f634421feb086b17f585318bfac443a77d6068e2feb182a9df58d118bfac4c1a77d634453b56541c13e6a4358af35298c579aa21d37cd434715e6ac154df35688c579aa60d37cd5a229ba32a8e08f7421ac57ba14c62bdd110e9bee81a38af7460aa6fba34462bdd13069bee8d114dd59507047b310d627d98a6313ecc8874cf660d1c4fb3305533d99a2313ecc9834cf66688a659f34401feb086b15f585318afac443a6fd6068e2beb182a9bf58d118afac4c1a6fd6344536e6541c11f4a43589fa5298c4fd2a21d33e9434713f4ac154c 0xfa5688c4fd2a60d33e95a2299a7ad1007fac21ac4fd614c627eb110e99f581a389fac60aa67d6344627eb130699f58d114cd7c68803fd610d3c3eb0a61e1f5888687fac0d1787d630521feb1a21e1f5898287fac68843fd634420f70d4a45bb94e5014dc388d496e88b185376295125f58d102dde5053496f634424b7b1a21dec7d62286de505318ee1c469d56b3b043bb8711a74dec688189d2f0d077762950ebbb14a874de50533afd634421b79414ce9f58d1080de521a3fef63441d77b1304ffbd8d1074dec6883f6f63440ff7563047bbb951041ddab08176f2a608f719531c3fbb95102e9dab88116f63441077a9c205df58d10d1d2f60a237573842797b9c2073bd8d102e9ea7881179734427a7b9a2073e54f10939ea788604faa608f61d531c3f3bd5102eddab081123ac6387feb1a22b3bca9821cddca88117ce54425f78d504e53dcd102edea708117d634427b7b1a2073f54e1093dea708606f634408beb1a212fbca98272fac68849ef6344303eb1a21ddf58d1078fac6883e6f63441ef7b1a207dbab1823bddca881deed58410379530477f4a9835cc654c71ceee544103e8d506af66ed101adec6881def5384103eb1a22b9858d1e39faa708abcbba6086b7b1a2081f4a98357737a880d7d634455d5de30435f58d10daba35c1604d53e4302cf9a200dbd8d103cdd58c11d6ee5440eb76ac2043bca9823a) (cond (Nat.ble 5 w) 0xfa54c1ac6f2a6086f772a2043f46a8296de354138ef63440eb7a9c2043f58d1158dec6880dfd538425b7a9c20e3bd8d1021fa54c14b6f2a609c7eb1a212dbd8d1071fac68876fd2a609efeb1a20f7f58d107add58c108eed5840427b982aab8ca98e129dea0aa8cec5c502f7a9c2021f58d114ffac688054f73055467a1e2817e5cc14dfba35c1114d7b440e55fa30435bd8d11558750d7096ee54454776ac2017bca983569f50d1ab6f2a6084f772a21173bd4148bf9ca88426f63445477a9c2017f58d10dfd2f60a1cd998e88885f334435bd8d108b9ee60a45fd6344213cb982977e5cc14c0fac6885dfd63441cbeb1a2181f58d1071fac68802ee2354983731aa0c1b98d0a6ddec688306f63409b77b1a20dbbd8d106cbf4688305fa3409b6fd1a20db7e8d106cfac688386ea9119bf774888dfbba4286ede521a37ef29099bb794868dc7e8d506d3f46a8360fa3549b37b1a20d719e2e438fac6883015f474438bfa2a21d087d6aeb33e6a88732275abad113bd5d7087d6a48fac68837cd7b4099e6bda20cf1a3c5c633bc6a836fd5464477eae2223bbba428ecfac6888eef2909bb3794869d9f58d106adec68134ef63441a77b1a20d11dc47438f8c6a8317d63441b44771e9d622b8f6ebfab508b986ae3e3afeb1322e7f58d1173fac688316f6344197eb1a20dd1ab88e63f8c6a834fc63541846f1aa4d9f55190ec 0xfab888767d5a845cbeb1a21d9f5899172fac688b97d63441a7eb1a20c3f58d1066dec688327d290d1b252f2e09128797248f8c68532fd63441b2c670e89162387648f9d21432d68e1e123e9484ccbf4a43465843cbd247d6340997eb1a20cbf58d105ffa521a35fc23549a3e31aa0d1f18d0a64fac68835fca9119a3e74888d1f3a42864fa521a347d2909993e94868c9f58d1068fac681327d6344193eb1a20bd0beb5037fac6888731d4d4d890ee6a6c41f5352420d786e75f872745c3c39aa2e1087d6a45fac68833b5c1ba15fc39aa0b91a3c5c580d7d4c75fd62645c3eb1a22e1abea1037d43ea122fd63444cbeb1322e3f58d1171fac6882e66af06163eb1a20b7f58d105afac68875ebe14c4ebeb1a2091f58d112dd1a3e8216be14c4abdd1a208bee8d112cb1a3f0215de14c4abeb1a208bf58d112c1a347d23fd538414feb1a20c7f58d105dfaa7082c7d5384167eb1a20a737ac1434d7c2982a7d6344163eb1a20b2e6f41436fac6882b7d63440cfeb1a20abf58d1162dc3529216e539410b72a3159fbd8d1042dec4c167ef634433f7b1a232bf14e5031fac688026e1a948b3729ca059b9518a32fac6882bee88b193b760d889dbb14a84dde521a277d62608c779414c9bf58d1031de521a26ef63440b37b130465bd8d1032dec688267d6344143e953047ff58d103ffac6881f7d63444eb75630655bb95112a)) (cond (Nat.ble 2 w) (cond (Nat.ble 3 w) 0xddab08c46f2a60cabe953053bbca98386ddca88c47d1aa0b07e8d506abbd8d112adea708c47d63442777b1a230df54e10c1faa708aaef6344623e9530583f4a98355fac68860fd6344556c2bb1847778d103d9bd4c11efd63440f3eb1a21aff58d1011fac68827fd63440f7eb1a2083f58d103bfac688957d538440a0b8f6a01bb56114bfac688817d634424759d10e91bb95114b951f830731e15704beb1a20a9bd4e10defac68817ef6344363ea9c20e7f54e1151dec6886f7d63441dfeb1a22adf58d1073fac688a8cbba608798f2a383f35ed102efac6881d5f888d05f8b1a382dee80a638e2c68e1bfba02991f8b1a3889f58d1017ef40550b7d63440e3eb1a208fde80aa37ef4055227ba02985beb1a202df58d1015f740531bfba029913eb1a2105ee80a636fac6881bfd63440dbeb1a2089f58d1035fac6880a6e5462877eb1a2085f5898234fac6881a6ec52a403cb9a2058674f509413b5a94a6f634436672b3143bf58d104efac4c111fd634408f72a3143df58d102c3ba7284a0dda94a527b9a21b3f58d1085fac4c13aef28299dbeb1a20ebbca43476fac68815ef62608ab7b1a2055bd8d1029f8a728497d63440751f1ea033f58d10cff8a7284a7d634440223e87a97f58d1094fac6883cfd63442494bc87a972f4f101953d073107c53941d3eb1a209bf58d101ef8a7281523f39409beb1a2065f14e5076 0x19f3626cfc5394543eb1a20edf58d107ffac6883efd63441d3eb1a22a1f58d102a97e688137d63440a37b1a204ff14e50effa521acafc1a94b67e29ca1b2d6347820fac688cafc88b1b67e60d89b246717a20fa521a6cfd6260bbcdd1ae041f58d10ef1744f9107d6344365cd48e840a6a0f620fac68812fc53941fbe9486899f06a5229f8a72814fc546289feb1a2099f222c629f9836214fcc52a09fe9486853f589827efa505313fd63441fbe948684ff58d1029fac4c113fd634409feb1a2049f58d1149fa54c16b7d2a60843eb1a21adf58d1010fac68825fd2a608bbeb1a205df58d1040fac688c47d2a60d2feb1a2297f58d1003fa54c16f7d2a60b6f59d10c25f4a982209aa7c806fd2a6082feb1a21bdf58d1020fac6886de97b0504ae8d7041bf58d100bfac68847fd2a60a07e9530517f58d1081fac68845fd634409be9530445f58d1022fac68810f9730561b8b1a3a91e3d414d8e1ca8e097973053638b1a3825e5cc144ae2c68e0ff9730511b8b1a3873f58d1186eae60ca47ce544363a7a83025e5cc1548fac688a47d634400bc7a82825f3951012f9ca8809fd6344363ab983025f58d104afac6882375730607fab983073e5cc1412fac688097d634404fcb98283fe5cc1439fac6880ffd6344073eb1a2073f58d101be6563224f0d43a867cb814c93ccac6419f6158324f4c5c603b9958c81dc8762c0d) (cond (Nat.ble 1 w) 0xeb50e124f6b116067e4e50493e11ab40ef9394107760e52837dc8c6093ee46300efac68824f60e5283bad438433d317180df08d5a0cfb918c067d8560c1bf58d100ef08d5a06fd6344067e4e5041bf58d100dfac688067d294c317a94e6189f4ad10c5f998a865752bc4313a666a121f58530c5eac398627d6344317e66a8195d58f10c4e99ba0487d614c32bab0e6121f58d10cafac6887df563c42437b1a228ff4a530c4fa5298affd294c06be95a2189f3315090fa5688affd2b4406be662a1abf3315006fac298627d614c57feb0a6035f58d10c4f99aa0487d634457feb1a2035f33540d5f99aa0037d614c243eb0a61abf5853006fac688482f63c451feb1a21abf58d1006fac68804ef6344023e9486b29f4a53194f9086bc2fd2868e53e660ab0bf4ad1194f908e9c2fccc54617e654168ff5843594fac298ca7c8531e17eb034729f3344585fac688ca7c8570e17e66a830bf32a8947fac21ac2fd614c617eb110e8ff581a385fac60aa3fd6344617eb13068ff58d1147fac68800fd290d64fe94a6327f210d6d4fa50d1c9fccc15353e95a2327f211d2d4f998a86a7cca82823eb086b27f5853193f90a636a7d6068e4fe66889a9f58d1193f90ae16a7ccd50353e6551011f58434d4fac2986a7d6221823eb0345a9f58c1408fac6886a7d6260823eb1a2011f58d1007fac688ccf1ac68e639d634331c8d63597 0xeb58c8cc74358ce5fa3ac632fd11ac796ef5888cc763588e5fb3ac432fd91ac596ed6b08cbf686b0e5bb475832dda235992f35688cc783568e5fc3ab432fe11ab596f16ac8cbf886ace5bc475632de2235792f1ea88cbf8c6a8e5bc675432de3235592f1ad48cb78d0d4e4bc68ea325e3446b84f74688cc7a3468e5fd3a3432fe91a3596f568c8cbfa868ce5bd474632dea234792f5e888cbfac688e5bd674432deb234592f5ad08cb7ad0d0e4bd68e8325eb446984f66688cbfb0668e5bd873432dec233592f62cc8cb7b10cce4bd88e6325ec446784f63c88cb7b18c8e4bd8ce4325ec646584f63588c97b1a18e13d8d1c309ec688d46fac688cc7c2c68e5fe363432ff1163596f958c8cbfc858ce5be46c632df222c792f9d888cbfcc588e5be66c432df322c592f9ab08cb7cd0b0e4be68d8325f3445984fa5688cbfd0568e5be86b432df422b592fa2ac8cb7d10ace4be88d6325f4445784fa3a88cb7d18a8e4be8cd4325f4645584fa3548c97d1a14e13e8d1a309f4688b46fac688cbfd4468e5bea63432df5223592faa8c8cb7d508ce4bea8c6325f5444784fab888cb7d5888e4beacc4325f5644584fab508c97d5a10e13ead18309f5688946fac688cb7d6068e4beb0b4325f5843584fac4c8c97d620ce13eb116309f5888746fac688c97d6308e13eb194309f58c8546fac688c27d6340d1beb1a228df58d1000)))))
private def wit8Code (i : Nat) : Nat := evalNat i fun i => Nat.mod (Nat.shiftRight (wit8CodeW (Nat.div i 124)) (Nat.mul 33 (Nat.mod i 124))) 8589934592
private def wit8Off (i : Nat) : Nat := tb 0x41ea070ff47e8be25ed2f4178abb15d42e79723b84dbb6d9b6beb56da76d0f66fb2e5932c7862eb0cd806ba35c02d7167cb185792b2954aa85530a9014289ea4df26392ce93d491a41d1ce8c9453a2390d48404041fb0f827933af9cd8e326fe3709ae8d3667932998bcc1c5f12e916c0b1a5672a314949f24de26092a090645921d90207a43961a70ccc60c2d41560a544fa26312288b04221f70ed06ec3481880b4851424610007182d8100000 13 8192 i
private lemma okExt2 : ((List.range 1).all fun i => checkRowP g2Get 2 (g1Get i) 1 wit2Code (wit2Off i)) = true := by decide +kernel
private lemma okExt3 : ((List.range 2).all fun i => checkRowP g3Get 3 (g2Get i) 2 wit3Code (wit3Off i)) = true := by decide +kernel
private lemma okExt4 : ((List.range 3).all fun i => checkRowP g4Get 7 (g3Get i) 3 wit4Code (wit4Off i)) = true := by decide +kernel
private lemma okExt5 : ((List.range 7).all fun i => checkRowP g5Get 14 (g4Get i) 4 wit5Code (wit5Off i)) = true := by decide +kernel
private lemma okExt6 : ((List.range 14).all fun i => checkRowP g6Get 38 (g5Get i) 5 wit6Code (wit6Off i)) = true := by decide +kernel
private lemma okExt7 : ∀ c < 2, ((List.range 19).all fun d => evalNat (19 * c + d) fun i => checkRowP g7Get 107 (g6Get i) 6 wit7Code (wit7Off i)) = true := by
 intro c hc; interval_cases c <;> decide +kernel
private def okExt8Range (lo hi : Nat) : Bool :=
 (List.range (hi - lo)).all fun d => evalNat (lo + d) fun i => checkRowP g8Get 410 (g7Get i) 7 wit8Code (wit8Off i)
set_option maxHeartbeats 0 in
private lemma okExt8_c : ∀ c < 11, okExt8Range (10 * c) (min (10 * c + 10) 107) = true := by
 intro c hc; interval_cases c <;> decide +kernel
private lemma okExt8_all (i : Nat) (hi : i < 107) : checkRowP g8Get 410 (g7Get i) 7 wit8Code (wit8Off i) = true := by
 have h := okExt8_c (i / 10) (by omega)
 unfold okExt8Range at h; simp only [List.all_eq_true, List.mem_range, evalNat_eq] at h
 have h3 := h (i - 10 * (i / 10)) (by omega); rwa [Nat.add_sub_cancel' (by omega)] at h3
private lemma comap_cliqueFree {α β : Type*} {G : SimpleGraph β} (f : α ↪ β) (hG : G.CliqueFree 3) :
   (G.comap f).CliqueFree 3 := by
 intro s hs; refine hG (s.map f) ⟨?_, by simp [hs.2]⟩
 intro x hx y hy hxy; simp only [coe_map, Set.mem_image, mem_coe] at hx hy
 obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
 exact hs.1 ha hb (fun hab => hxy (congrArg f hab))
private lemma canon1_exists (G : SimpleGraph (Fin 1)) :
   ∃ i : Fin 1, ∃ π : Equiv.Perm (Fin 1), G = (graphOfNat 1 (g1Get i.val)).comap π := by
 refine ⟨0, Equiv.refl _, ?_⟩; ext a b; rw [Subsingleton.elim a b]; simp [SimpleGraph.irrefl]
private lemma canon2_exists (G : SimpleGraph (Fin 2)) (hG : G.CliqueFree 3) :
   ∃ i : Fin 2, ∃ π : Equiv.Perm (Fin 2), G = (graphOfNat 2 (g2Get i.val)).comap π := by
 obtain ⟨j, π, hπ⟩ := canon1_exists (G.comap Fin.castSuccEmb)
 have hsymP : isSymLoopless 1 (g1Get j.val) = true := by
   have h := sym1_ok; simp only [List.all_eq_true, List.mem_range] at h; exact h j.val j.isLt
 have hsymN : ∀ m < 2, isSymLoopless 2 (g2Get m) = true := by
   have h := sym2_ok; simp only [List.all_eq_true, List.mem_range] at h; exact h
 have hrow : checkRowP g2Get 2 (g1Get j.val) 1 wit2Code (wit2Off j.val) = true := by
   have h := okExt2; simp only [List.all_eq_true, List.mem_range] at h; exact h j.val j.isLt
 exact canon_step (by decide : 0 < 1) g2Get (g1Get j.val) wit2Code (wit2Off j.val) hsymP hsymN hrow G hG π hπ
private lemma canon3_exists (G : SimpleGraph (Fin 3)) (hG : G.CliqueFree 3) :
   ∃ i : Fin 3, ∃ π : Equiv.Perm (Fin 3), G = (graphOfNat 3 (g3Get i.val)).comap π := by
 obtain ⟨j, π, hπ⟩ := canon2_exists (G.comap Fin.castSuccEmb) (comap_cliqueFree Fin.castSuccEmb hG)
 have hsymP : isSymLoopless 2 (g2Get j.val) = true := by
   have h := sym2_ok; simp only [List.all_eq_true, List.mem_range] at h; exact h j.val j.isLt
 have hsymN : ∀ m < 3, isSymLoopless 3 (g3Get m) = true := by
   have h := sym3_ok; simp only [List.all_eq_true, List.mem_range] at h; exact h
 have hrow : checkRowP g3Get 3 (g2Get j.val) 2 wit3Code (wit3Off j.val) = true := by
   have h := okExt3; simp only [List.all_eq_true, List.mem_range] at h; exact h j.val j.isLt
 exact canon_step (by decide : 0 < 2) g3Get (g2Get j.val) wit3Code (wit3Off j.val) hsymP hsymN hrow G hG π hπ
private lemma canon4_exists (G : SimpleGraph (Fin 4)) (hG : G.CliqueFree 3) :
   ∃ i : Fin 7, ∃ π : Equiv.Perm (Fin 4), G = (graphOfNat 4 (g4Get i.val)).comap π := by
 obtain ⟨j, π, hπ⟩ := canon3_exists (G.comap Fin.castSuccEmb) (comap_cliqueFree Fin.castSuccEmb hG)
 have hsymP : isSymLoopless 3 (g3Get j.val) = true := by
   have h := sym3_ok; simp only [List.all_eq_true, List.mem_range] at h; exact h j.val j.isLt
 have hsymN : ∀ m < 7, isSymLoopless 4 (g4Get m) = true := by
   have h := sym4_ok; simp only [List.all_eq_true, List.mem_range] at h; exact h
 have hrow : checkRowP g4Get 7 (g3Get j.val) 3 wit4Code (wit4Off j.val) = true := by
   have h := okExt4; simp only [List.all_eq_true, List.mem_range] at h; exact h j.val j.isLt
 exact canon_step (by decide : 0 < 3) g4Get (g3Get j.val) wit4Code (wit4Off j.val) hsymP hsymN hrow G hG π hπ
private lemma canon5_exists (G : SimpleGraph (Fin 5)) (hG : G.CliqueFree 3) :
   ∃ i : Fin 14, ∃ π : Equiv.Perm (Fin 5), G = (graphOfNat 5 (g5Get i.val)).comap π := by
 obtain ⟨j, π, hπ⟩ := canon4_exists (G.comap Fin.castSuccEmb) (comap_cliqueFree Fin.castSuccEmb hG)
 have hsymP : isSymLoopless 4 (g4Get j.val) = true := by
   have h := sym4_ok; simp only [List.all_eq_true, List.mem_range] at h; exact h j.val j.isLt
 have hsymN : ∀ m < 14, isSymLoopless 5 (g5Get m) = true := by
   have h := sym5_ok; simp only [List.all_eq_true, List.mem_range] at h; exact h
 have hrow : checkRowP g5Get 14 (g4Get j.val) 4 wit5Code (wit5Off j.val) = true := by
   have h := okExt5; simp only [List.all_eq_true, List.mem_range] at h; exact h j.val j.isLt
 exact canon_step (by decide : 0 < 4) g5Get (g4Get j.val) wit5Code (wit5Off j.val) hsymP hsymN hrow G hG π hπ
private lemma canon6_exists (G : SimpleGraph (Fin 6)) (hG : G.CliqueFree 3) :
   ∃ i : Fin 38, ∃ π : Equiv.Perm (Fin 6), G = (graphOfNat 6 (g6Get i.val)).comap π := by
 obtain ⟨j, π, hπ⟩ := canon5_exists (G.comap Fin.castSuccEmb) (comap_cliqueFree Fin.castSuccEmb hG)
 have hsymP : isSymLoopless 5 (g5Get j.val) = true := by
   have h := sym5_ok; simp only [List.all_eq_true, List.mem_range] at h; exact h j.val j.isLt
 have hsymN : ∀ m < 38, isSymLoopless 6 (g6Get m) = true := by
   have h := sym6_ok; simp only [List.all_eq_true, List.mem_range] at h; exact h
 have hrow : checkRowP g6Get 38 (g5Get j.val) 5 wit6Code (wit6Off j.val) = true := by
   have h := okExt6; simp only [List.all_eq_true, List.mem_range] at h; exact h j.val j.isLt
 exact canon_step (by decide : 0 < 5) g6Get (g5Get j.val) wit6Code (wit6Off j.val) hsymP hsymN hrow G hG π hπ
private lemma canon7_exists (G : SimpleGraph (Fin 7)) (hG : G.CliqueFree 3) :
   ∃ i : Fin 107, ∃ π : Equiv.Perm (Fin 7), G = (graphOfNat 7 (g7Get i.val)).comap π := by
 obtain ⟨j, π, hπ⟩ := canon6_exists (G.comap Fin.castSuccEmb) (comap_cliqueFree Fin.castSuccEmb hG)
 have hsymP : isSymLoopless 6 (g6Get j.val) = true := by
   have h := sym6_ok; simp only [List.all_eq_true, List.mem_range] at h; exact h j.val j.isLt
 have hsymN : ∀ m < 107, isSymLoopless 7 (g7Get m) = true := by
   have h := sym7_ok; simp only [List.all_eq_true, List.mem_range] at h; exact h
 have hrow : checkRowP g7Get 107 (g6Get j.val) 6 wit7Code (wit7Off j.val) = true := by
   have h := okExt7 (j.val / 19) (by have := j.isLt; omega); simp only [List.all_eq_true, List.mem_range, evalNat_eq] at h
   have h3 := h (j.val - 19 * (j.val / 19)) (by omega); rwa [Nat.add_sub_cancel' (by omega)] at h3
 exact canon_step (by decide : 0 < 6) g7Get (g6Get j.val) wit7Code (wit7Off j.val) hsymP hsymN hrow G hG π hπ
private lemma canon8_exists (G : SimpleGraph (Fin 8)) (hG : G.CliqueFree 3) :
   ∃ i : Fin 410, ∃ π : Equiv.Perm (Fin 8), G = (graphOfNat 8 (g8Get i.val)).comap π := by
 obtain ⟨j, π, hπ⟩ := canon7_exists (G.comap Fin.castSuccEmb) (comap_cliqueFree Fin.castSuccEmb hG)
 have hsymP : isSymLoopless 7 (g7Get j.val) = true := by
   have h := sym7_ok; simp only [List.all_eq_true, List.mem_range] at h; exact h j.val j.isLt
 have hsymN : ∀ m < 410, isSymLoopless 8 (g8Get m) = true := by
   have h := sym8_ok; simp only [List.all_eq_true, List.mem_range] at h; exact h
 have hrow : checkRowP g8Get 410 (g7Get j.val) 7 wit8Code (wit8Off j.val) = true := okExt8_all j.val j.isLt
 exact canon_step (by decide : 0 < 7) g8Get (g7Get j.val) wit8Code (wit8Off j.val) hsymP hsymN hrow G hG π hπ
private def dirEdges8 (g : Nat) : Int :=
 ((List.range 8).map fun i => ((List.range 8).map fun j => if adj8 g i j then (1 : Int) else 0).sum).sum
private lemma dirEdges8_eq {g : Nat} (hsym : isSymLoopless 8 g = true) :
   dirEdges8 g = ∑ i : Fin 8, ∑ j : Fin 8, if (graphOfNat 8 g).Adj i j then (1 : Int) else 0 := by
 unfold dirEdges8
 have h8 : ∀ f : Fin 8 → Int, (∑ i : Fin 8, f i) = ((List.range 8).map fun i => if h : i < 8 then f ⟨i, h⟩ else 0).sum := by
   intro f; rw [Fin.sum_univ_eight]; simp [List.range_succ]; ring
 rw [h8]; congr 1
 refine List.ext_getElem (by simp) fun i h1 h2 => ?_
 have hi : i < 8 := by simp at h1; exact h1
 simp only [List.getElem_map, List.getElem_range, hi, ↓reduceDIte]
 rw [h8]; congr 1
 refine List.ext_getElem (by simp) fun j h3 h4 => ?_
 have hj : j < 8 := by simp at h3; exact h3
 simp only [List.getElem_map, List.getElem_range, hj, ↓reduceDIte, graphOfNat_adj_iff hsym]
private def evalEloC (g : Nat) : Int := (194 * 96909120 * 720 : Int) * (276 * dirEdges8 g - 5320)
private lemma evalEloC_eq {g : Nat} (hsym : isSymLoopless 8 g = true) :
   (194 * 1730520 : Int) * ∑ π : Equiv.Perm (Fin 8), F_elo ((graphOfNat 8 g).comap π) = evalEloC g := by
 simp_rw [F_elo_comp_perm, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
 have h8f : (Nat.factorial 8 : Int) = 40320 := by decide
 unfold F_elo evalEloC; rw [dirEdges8_eq hsym, h8f]; ring
private def dotVec (vf : Nat → Nat → Int) (a b : Nat) : Nat → Int → Int
 | 0, acc => acc
 | k' + 1, acc => evalInt (acc + vf k' a * vf k' b) fun acc' => dotVec vf a b k' acc'
private lemma dotVec_eq (vf : Nat → Nat → Int) (a b : Nat) :
   ∀ k acc, dotVec vf a b k acc = acc + ∑ i ∈ Finset.range k, vf i a * vf i b
 | 0, acc => by simp [dotVec]
 | k' + 1, acc => by unfold dotVec; simp only [evalInt_eq, dotVec_eq vf a b k', Finset.sum_range_succ]; ring
private def checkQ0 (nf nvec : Nat) (vf : Nat → Nat → Int) (q : Nat → Nat → Int) : Bool :=
 (List.range nf).all fun a => (List.range nf).all fun b =>
   decide (q a b = dotVec vf a b nvec 0) && decide (q a b = q b a)
private lemma checkQ0_sound {nf nvec : Nat} {vf q : Nat → Nat → Int}
   (h : checkQ0 nf nvec vf q = true) :
   (∀ a < nf, ∀ b < nf, q a b = ∑ k : Fin nvec, vf k.val a * vf k.val b) ∧
   (∀ a < nf, ∀ b < nf, q a b = q b a) := by
 unfold checkQ0 at h
 simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
 refine ⟨fun a ha b hb => ?_, fun a ha b hb => (h a ha b hb).2⟩
 rw [(h a ha b hb).1, dotVec_eq, zero_add, ← Fin.sum_univ_eq_sum_range]
private def actKey2Swap (fk : Nat) : Nat :=
 let t0 := (fk / 144) % 12; let t1 := (fk / 12) % 12; let t2 := fk % 12
 let p := sort3Nat (swapCode2 t0) (swapCode2 t1) (swapCode2 t2)
 (p.1 * 12 + p.2.1) * 12 + p.2.2
private lemma actKey2Swap_eq (fk : Nat) : actKey2 (Equiv.swap 0 1) fk = actKey2Swap fk := by
 unfold actKey2 actKey2Swap; simp [Equiv.swap_apply_left]
private def checkFk2Aut (fk2Tab afSwap : Nat → Nat) : Bool :=
 (List.range 12).all fun t0 =>
   (List.range (12 - t0)).all fun d1 =>
     evalNat (t0 + d1) fun t1 =>
       (List.range (12 - t1)).all fun d2 =>
         evalNat (t1 + d2) fun t2 =>
           evalNat ((t0 * 12 + t1) * 12 + t2) fun fk =>
             fk2Tab (actKey2Swap fk) == afSwap (fk2Tab fk)
private lemma checkFk2Aut_sound {fk2Tab afSwap : Nat → Nat} (h : checkFk2Aut fk2Tab afSwap = true) :
   ∀ t0 < 12, ∀ t1 < 12, ∀ t2 < 12, t0 ≤ t1 → t1 ≤ t2 →
     fk2Tab (actKey2 (Equiv.swap 0 1) ((t0 * 12 + t1) * 12 + t2)) = afSwap (fk2Tab ((t0 * 12 + t1) * 12 + t2)) := by
 unfold checkFk2Aut at h
 simp only [List.all_eq_true, List.mem_range, evalNat_eq, beq_iff_eq] at h
 intro t0 ht0 t1 ht1 t2 ht2 h01 h12
 have h1 := h t0 ht0 (t1 - t0) (by omega)
 rw [Nat.add_sub_cancel' h01] at h1
 have h2 := h1 (t2 - t1) (by omega)
 rw [Nat.add_sub_cancel' h12] at h2
 rw [actKey2Swap_eq]; exact h2
private def checkOmSwap2 (nf : Nat) (afSwap : Nat → Nat) (omTri : Nat → Nat → Nat) : Bool :=
 (List.range nf).all fun a =>
   (List.range (nf - a)).all fun d =>
     evalNat (a + d) fun b =>
       evalNat (afSwap a) fun fa => evalNat (afSwap b) fun fb =>
         (if fa ≤ fb then omTri fa fb else omTri fb fa) == omTri a b
private lemma checkOmSwap2_sound {nf : Nat} {afSwap : Nat → Nat} {omTri : Nat → Nat → Nat}
   (h : checkOmSwap2 nf afSwap omTri = true) :
   ∀ a < nf, ∀ b < nf, a ≤ b →
     (if afSwap a ≤ afSwap b then omTri (afSwap a) (afSwap b) else omTri (afSwap b) (afSwap a)) = omTri a b := by
 unfold checkOmSwap2 at h; simp only [List.all_eq_true, List.mem_range, evalNat_eq, beq_iff_eq] at h
 intro a ha b hb hab; have h1 := h a ha (b - a) (by omega); rwa [Nat.add_sub_cancel' hab] at h1
private def checkOv2Range (nf nvec : Nat) (vf : Nat → Nat → Int) (afSwap : Nat → Nat)
   (omTri : Nat → Nat → Nat) (ov : Nat → Int) (lo hi : Nat) : Bool :=
 (List.range (hi - lo)).all fun da =>
   evalNat (lo + da) fun a =>
     (List.range (nf - a)).all fun db =>
       evalNat (a + db) fun b =>
         evalNat (afSwap a) fun fa => evalNat (afSwap b) fun fb =>
           let k2 := if fa ≤ fb then fa * 1024 + fb else fb * 1024 + fa
           if a * 1024 + b ≤ k2 then
             decide (ov (omTri a b) = dotVec vf a b nvec 0 + dotVec vf fa fb nvec 0)
           else true
private lemma checkOv2Range_sound {nf nvec : Nat} {vf : Nat → Nat → Int} {afSwap : Nat → Nat}
   {omTri : Nat → Nat → Nat} {ov : Nat → Int} {lo hi : Nat}
   (h : checkOv2Range nf nvec vf afSwap omTri ov lo hi = true) :
   ∀ a, lo ≤ a → a < hi → ∀ b < nf, a ≤ b →
     pairLex (a, b) ≤ pairLex (pairOrd (afSwap a) (afSwap b)) →
     ov (omTri a b) = (∑ k : Fin nvec, vf k.val a * vf k.val b) +
       (∑ k : Fin nvec, vf k.val (afSwap a) * vf k.val (afSwap b)) := by
 unfold checkOv2Range at h; simp only [List.all_eq_true, List.mem_range, evalNat_eq] at h
 intro a hlo hhi b hb hab hmin
 have h1 := h (a - lo) (by omega); rw [Nat.add_sub_cancel' hlo] at h1
 have h2 := h1 (b - a) (by omega); rw [Nat.add_sub_cancel' hab] at h2
 have hle : a * 1024 + b ≤ (if afSwap a ≤ afSwap b then afSwap a * 1024 + afSwap b else afSwap b * 1024 + afSwap a) := by
   unfold pairLex pairOrd at hmin; split_ifs at hmin ⊢ <;> exact hmin
 simp only [hle, ↓reduceIte, decide_eq_true_eq] at h2
 rw [h2, dotVec_eq, dotVec_eq, zero_add, zero_add, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
private def checkCutsBd (r6List : List Nat) (cutsByRi : Nat → List (Int × Nat × Nat × Int)) : Bool :=
 r6List.all fun ri => (cutsByRi ri).all fun x =>
   decide (0 ≤ x.1) &&
   ((List.range 6).all fun i => decide (dec4 x.2.1 i ≤ 8)) &&
   ((List.range 64).all fun m => decide (dec4 x.2.2.1 m ≤ 8))
private lemma dec4_nonneg (w i : Nat) : 0 ≤ dec4 w i := Int.natCast_nonneg _
private lemma checkCutsBd_sound {r6List : List Nat} {cutsByRi : Nat → List (Int × Nat × Nat × Int)}
   (h : checkCutsBd r6List cutsByRi = true) :
   ∀ ri ∈ r6List, ∀ x ∈ cutsByRi ri,
     0 ≤ x.1 ∧ (∀ i : Fin 6, 0 ≤ dec4 x.2.1 i.val ∧ dec4 x.2.1 i.val ≤ 8) ∧
     (∀ m : Fin 6 → Bool, 0 ≤ dec4 x.2.2.1 (mask6OfBool m) ∧ dec4 x.2.2.1 (mask6OfBool m) ≤ 8) := by
 unfold checkCutsBd at h
 simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
 intro ri hri x hx
 obtain ⟨⟨hw, hp⟩, hpo⟩ := h ri hri x hx
 refine ⟨hw, fun i => ⟨dec4_nonneg _ _, hp i.val i.isLt⟩, fun m => ⟨dec4_nonneg _ _, ?_⟩⟩
 have hmlt : mask6OfBool m < 64 := sum_pow2_lt (by decide : 0 < 6) m
 exact hpo (mask6OfBool m) hmlt
private def b0Fk (i : Nat) : Nat := tb 0xfffebfd3ff4ffdfff8 3 8 i
private def b0VfF (i : Nat) : Int := ti 0x1d62851a1c017f3d1acec8f3f2411684 9 512 127 i
private def b0Vf (k a : Nat) : Int := if a < 7 then b0VfF (k * 7 + a) else 0
private def b0QF (i : Nat) : Int := ti 0xad542d1a230910350474c74a21eed0b4689c1638b41ee15518826c83fdd23090e2d084443fa21b5a145e87dd040d41ee14fe887e753d15a18a0fc0e474c54621b5a0f456be56000020411d28826c8517a218a000017ec43cb81eed0ff747dd03f03a0410f2e07e66 17 131072 32308 i
private def b0Q (a b : Nat) : Int := if a < 7 ∧ b < 7 then b0QF (a * 7 + b) else 0
private lemma b0_fk : ∀ fk, b0Fk fk < 8 := fun fk => by unfold b0Fk tb; exact Nat.mod_lt _ (by decide)
private lemma b0_qok : checkQ0 8 2 b0Vf b0Q = true := by decide +kernel
private lemma b0_qb : ∀ a < 8, ∀ b < 8, 0 ≤ b0Q a b + 32308 ∧ b0Q a b + 32308 ≤ 4688409600 := by decide +kernel
private lemma b0_eval {g : Nat} (hsym : isSymLoopless 8 g = true) :
 (∑ k : Fin 2, ∑ π : Equiv.Perm (Fin 8), F_sos8 (s := 0) (d := 4) rfl (graphOfNat 0 0) (fun G S => b0Vf k.val (b0Fk (fk0N G S))) ((graphOfNat 8 g).comap π)) = evalS0C (2 ^ 75) 32308 b0Fk b0Q g := by
 have hq := checkQ0_sound b0_qok
 exact sos8_s0_eval_eq 2 b0Fk b0Vf b0Q b0_fk hq.1 (2 ^ 75) 4688409600 32308 b0_qb (by norm_num) (by norm_num) hsym
private def b2_0FkW (w : Nat) : Nat := evalNat w fun w => (cond (Nat.ble 1 w) 0x39e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e53e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79 0x39e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e794b9e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79479e50e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e799b9e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e796b9e79e79e79e79e79e797f9e79e79e79e79e79e79e79e79e79e79e77e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e793f9e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79379e4be79e79e79e79e79e79e79e79e79e79e79b79e79e79e79e79279e46e790f9e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e68e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e67e79979e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e64e798f9e62e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e61e79e79e79e79e79e79e79e79e79e79e79e79679e79e79e79e79e60e797b9e79e79e79e79e79c79e79e79e79e79636e56e79e79e79e5de79739e5be79e79e72e79c39e6fe79e79e395f5e55d39533e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e793b9e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79339e4ae79e79e79e79e79e79e79e79e79e79e79b39e79e79e79e79239e45e790b9e79e79e79e79e79e79e79e6ee79af9e6ae79a79e791f9e44e79079e40)
private def b2_0Fk (i : Nat) : Nat := evalNat i fun i => Nat.mod (Nat.shiftRight (b2_0FkW (Nat.div i 1365)) (Nat.mul 6 (Nat.mod i 1365))) 64
private def b2_0VfLW (w : Nat) : Nat := evalNat w fun w => (cond (Nat.ble 1 w) 0xe1bcf14fa7fdb0e78f2792006911a994c53cfa18de08c31f8116b371a4e56e325cac18ac541ec930985970862b5210cc9e025d4d162826f0ea32b21a8d1643d25d14 0x23cb75bc89071e763b3c887bb9d4eb4b7c2e628795cda8f2148ba1ca717a194df92d96b3e871c8e5218a627a315011819c34d262199961ae59fbd0d33f50e31648082411f4c7402bd5e985bcee351a6f15218b261c31cac351bed6f007db5a00806733a7cd63b1d9d2fc283d5f8f98bab9670f282b9f6b389311eb0f622f1b2a16831dd6d96cb8a92696cbe5b2aa84365b36c88b388cd97236482b9365c4cd466cac602d9a62f1ecd952465850e6cb65aafd70a65bad95ab6572f068be5b27b73ce65329bb9ca7284422c9193c5d2e9852d6539d12ca98a26e0cf463c59f4078af8a65363d011e8f39cc92cc5993d17f4f7b2f12d4f483d92aeb62af1d6ef6cb759ce666365b2e4633b1b2c66cc0562d96cb11aad077365c4d95ebb1cef55332db2ab83b6619602936588cc6fbb9b2d983b89dee655b65a0d95834d87026cc1596996cb66c6744cb1d8ec380a5d3c9e65b5d92cb58b253eb181bde02d37bc4da70f94ca64113743a18af58d341eae283b95dcff8d39556ee93b29a0ff6537deab278b99ccea6a3c61d0e74b9dbf0e8717174a7594014f03803e59ce741b3a2283502f57b4088b81c0b4753f1aeea64a3568ce68bf16906673c5ded768bbda4d9733a1aedb6cb6594929036590d974b25b2d97c33222ba6ca85b2dd752a5aad384b6523216cb7daedb6cb99acdf66365b2c6732b1b8ec6cb31b30369c195ed97936a210381b61eb1073399b2a1782dd6e9b663bdb4d377a51a6b05b285cab679395630582ad9e4fc7e321a8cf5eb51a0d974bd1decf74c69e907572f5deae6f30996f9572b9829f7cb85c2f46340db2d95d3812acb7da558efb8a4398cdc872d1b8dc824116eb459acdc2e95f38dd2dc7636daeeb5f36dd4d77a2f9c6eb5f3a9b6c87138dc6f862b8998cc4ebc9e0de6f411c6ee643c9dd1779361aef25135d9ca258be5f2ac6736db6ed5eb5dbebd7caf1def17035dded978bad92df70325aed56434d88c48038da6db6dbb9c0e7653297eec70321cee074b9d56db7037db6d86fba596cb6bb61a8d46e35db2df6bb45aeeb68b9db2eb763459ed46fb9da8d563b9d8edd6eb5dccc767b3db0ca66b79bcd872359cee66b3edccdb6eb29c2dd72385c8e572b5dc8dd6eb3db8d1683719cc66835dc6d168379aee76ab41c6d570365a4c773b2db2d975b69b0d975365e6bf6cb65aae066b75b2e56cb7590ed6ab318ad969381b2e667391b2cf7134dc6d96cb4dd6c66837db2c76cb91beec67365b2d772ba592d96cb35cccc6cb21b2ee62365b2ed6db798ad96a36596ea7539dd8c86cb65b2d96337da6d970b65bed16cb6584d46cb65e0d96f365a8d36cb79b2dd6e34db0d86e341a6da6d371b8d56e37198d36db71b0db69361b8e06e371c0dc6e37daad565b71b8dc6e339a4d76739196db6e345a4db6fb71bede6bb45bcd9)
private def b2_0VfL (i : Nat) : Int := evalNat i fun i => Int.subNatNat (Nat.mod (Nat.shiftRight (b2_0VfLW (Nat.div i 910)) (Nat.mul 9 (Nat.mod i 910))) 512) 217
private def b2_0VfH (i : Nat) : Int := ti 0x116d2dd2a96d2d8fc32da5522644cb9a84001a935299d7cdc5a5b636e2e91b1b44ce32a149b718e424dc328550aa76b90632c65f6551478f5ea8d224a51921e3b34791922343cc79071ebbb3838eb18e3c89bce59cb480c6d378f81f07b11a9a8c1d83a8cd65c07790b7203c965b904e3846a7171c18a38b8051222442c628f11e23e173f00e1739f67532a003de69500e003fb7bd6be3e42e6951f2153f062ad513b56a7e0fc246268af0fc2623f07d0fe1f83f080932d96bdc7e12cdf833f6391ca50d256dcfc168d0f7e0aedcdc457e0e01e239a8c0fc1f82a586b5360e53b7e0eadf82e788ca4e7cbf07e0e95bcbe67f4fc1f8467779091f83db7e1561443f07e131e1db71632fc237bf09f7015422e5843571f84c363afc1dfc0c7a8fc2113b471eef9f83f082700229c2c79afc1f03f06f5145c6c667e0cf9f1b6d8430853ad096db2de5bb3c87b3c566acd827066323e370d191d9b868993c61eb249e3239924746bed7df5c8e692d25e93e97e6fbdf4bb480702610c2f7e702622c219dcfbdf7c2f7df0ca443e9888b716e326819111c138265b091cfbd17a3069debe87d3049f4424824f3dfac2485afd68e42d7411ea3d415a38dfdbfbd279efadbd3cf7fb11e1e40d78afae1e4c781ab823537a78b1a9f2bf067cf2983cd97e0fc20b498690fc16b3f087ee85f83f0659289eccb47e101df83caa14e4e0b46889afc1e84107e0de1fc3e87e0e51fac2d898fc1f83f891ce59f5be87e0d49f845e767129c13f0 11 2048 1008 i
private def b2_0Vf (k a : Nat) : Int := if a < 57 then (if k < 17 then b2_0VfL (k * 57 + a) else b2_0VfH ((k - 17) * 57 + a)) else 0
private def b2_0AfF (i : Nat) : Nat := tb 0xe789b1d35cf2dafc2e7ecaaba689378a78e585db5b81679a6195dc5154cf24348e34818244c1cb14140a100 6 64 i
private def b2_0Af (a : Nat) : Nat := if a < 57 then b2_0AfF a else 57
private def b2_0OmFW (w : Nat) : Nat := evalNat w fun w => (cond (Nat.ble 1 w) (cond (Nat.ble 2 w) 0x390d1334e173ddff8fd0382e378fd0783e3b8d 0x38ccff81e2f8be2b89cfb80e2388e1f86e1742e1383e0b81e037fdfb3bde37bdf37ade77dddb7ecf37ddf37bdeb79de377ddb75ceb71dd374dcf72dc770dc36fbb2dab96e8ba6e7b9aeab8ee4b8ad4dbb39dab6ddb76cdaf6ada769da2e0d9f66cdf60d8f64d8b61d975ed7f5db7b5cd6b66ce365d9363d8b61d835fd7b5db7f5cd6f5ad6736d5758d6357d5b55d5354d4eddd4b51d4750d3f35d2f4ed3b4dd334bd2b4ad26dcd2347d1f46d1733c8b2ccbf30cbb2dcc72acaf29b6328c9b27c9724c8744d0f42d0740cff3ecf73ccef3abaf39ce337cdb35ccb34c4b01c2f0ec3f0dc3310c270ac22d6c1f05c1b04c0effc46fdccf32cc730cbf2ecb72ccaf2aca6dbca327c9b25c9323c8b02c8720c571cc7f1fc7b1dc731bc6f1ab5f19c6318c5f16c5315bfb14c4f12c4710c3f0ec370cc2f0ac2708b6707c1b05c1303c0b01c02ffbfafdbf2f1be2fbbeefabe6f8bdef7bdad5bd6f4bd2f3bcaf0bc6eebc2efbbaedb4ec1b32cfb42ceb36d1b2acbb26bab1ec5b1ac4b0ebfb4abdb0abeb02bcae6ecbaeeaba6e8b9ee6b96e4b8ee2b86e0b7edeb76dcb6edab66d8b5ed6b56c8b52b8a9ab1ad2b5aceb2adaafac2aea7eacaaaabaa6a8a92b7a8aa7a8ea5a869dab69cb4ed2b46d0b3eceb36ccb2ecab26c8b1ec6b16c4b0ec2b06c0afebeaf6bcaeebaa82b99463f92a4d93a4c92e4f9224991e3891643912429063d9423b9023c8fa3a8da468d2398beb8adeb6ad6b4aceb2ac6b0abeaeab6acaaeaaaa6a8a9ea6a96a4a8ea2a86a0a7e9ea7637a729ba4297a6a9aa6698a5e96a5a95a2e94a4e93a4a91a3e90a368fa3a8da328aa2e89a2a33a2688a1e75a0283a1282a06859fa7f9f66e9ee799ea789de73a1a719da729d2709b27c9ae6f8c66d9aa68a1e86a1684a0e82a06809fe7e9f67c9ee7a9e6789de769d6749ce729c6709be6e9b66c8ca6b9aa699a2679726399a669966498e6298a6195e6097e5f97a5d96e5c9665b96a599625695e5595a309565494e5394a519424f93a4d9324b92a499224791a459124390a419023f8fa3d8f23b8ea398e2378da358d2338ca318c22f8ba1c89e2a8ae298a22c896268921588a208861f87a1a8b6188761986e1784e2384616832148420e83e0d84a0a8ba2d8b22b8aa298a22789a258922388a218821f87a1d8721b86a198621785a158521384a118420f83a0d8320b82a097fa058220881e0681604812037e60280601801ff7f5fe7edfd7f1fb7e9f87e5f77e1f37ddf67d5f57d1f37c9f27c5f0779e97b1ed7adea7b9e77a1e675de4789e3785e0771ef769df76ddd765d5795d3761ce759d2741d173dd4731cd72dc96457f6298d6398c62d8f6218961d7861583611826057d6417b6017c5f97a5d9865d1795bd775cd715c9705d56d5b96c5a566318b42fcc230cc1300c42f4be2f0ad2e8b8) 0xb92dcb62c8c52c0b52c4b32bcab2eca92b8a42b0a8298a7294aa288a32849d260937c1ef7b9ed7b1eb7a9e97a1e7799e5791e3789e1781df779dd771db769d9761d7759d5751d3749d1741cf739cd731cb7296b281c9721bd711c771dc6715c470dc3709b8705c0701bf6f9bc6f5ba6f1bb6e9b96ddb86d9b76c9b66d5b46d1b36c9b16c5b06bd68271af6b9ad689a96b1ac6adaa6a5a86a1a7675a6695a5691a3685a267da16819f6799c6759b6719766d9a6659966197659966559459c9b651936496554d5e585625815f58d5c5755b5315955d58559555456453d54541525394a569485354352d475154651149505425013d4e4974fd3c4ed384610644514455134491643d10438ff4310a42d094210445d0241d03415013f50d3ed003d8fe3e8f83e4f73f0f43d4f33c0eb254f23bcee3a8e82488022c8e23c8d230902248a2207921884214832087e2447c2047d1fc7b1dc871d47a1c0781d0721cc711d86e1bc6d1a4631786c1a06718860175916418f6398d6318b62989621876198561183609816017f5f97d5f17b5e9795e1775d9755d1735c9715c16f5b96d5b16b5a89f5a56859d3e3c46b5996559163589615815f5795d5715b56959561575595555153549515414f5394d5314b52949521475194551143509415013f4f89a4f53c4ed3a3b4664e5384dd2c4cd364d9354d1334c9324c5274c12f4bd2e4b52b4b1294ad2a4a5284992749526485254912348d22485204811f4791b2591e4751c468e91851b46919461174591545113449114410f4390d4310b4290942107419054110340901400ff3f8fd3f0fb3e8f93e0f73d8f53d0f33c8f1264f03bcee3b4ec194eb3a8e93a0e7370e3398e6394e438ce2388e135ce037cdf378dd36cdc364db368d9360d635cd5358d1354d434cd3348d1340d033cce32c94338cd330ca3205f32cca324c831c5c128551605915c56168531505210c501384f1344c1205b1184b11c49114411443f1103a1083e0f03d0ec400e0390dc330b4270d8320c42c0a8260d4300ac2f0a425318c5310c3308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b268991a89825c96254940d093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f0b85e1745c16c5a1645815c561545414c521445013c4e1344c12c4a1244811c461144410c42104400fc3e0f43c0ec3a0e4380dc360d4340cc320c4300bc2e0b42c0ac2a0a42809c26094240642008c23088210801f07c1e0501d0701c06c1a060190581805c16054130501204c0e048110401003c0e0340d0300b0200302c0a024070140202007018050100100c0200400)
private def b2_0OmF (i : Nat) : Nat := evalNat i fun i => Nat.mod (Nat.shiftRight (b2_0OmFW (Nat.div i 819)) (Nat.mul 10 (Nat.mod i 819))) 1024
private def b2_0OmTri (a b : Nat) : Nat := b2_0OmF (a * (2 * 57 - a - 1) / 2 + b)
private def b2_0OvW (w : Nat) : Nat := evalNat w fun w => (cond (Nat.ble 1 w) (cond (Nat.ble 2 w) 0x16e9e2445d58f72666e2e78e739c3ad92231cb62bd5e8e5c144a726202b8e43eed1654503da8d139f683b2e01237246349812448c30b8d90b72a5d24f8c741625abf0fcbae5d921a3c3d64df8913a6d23e63b8cf73c4e85590d3ce61f448e644233f081ce304563bf058e643dbe88c2228d57d111525e48602904bd63d0c097bef643fe60f5f5e3cc298ea152412ab12c55e4577c19fa6c54ead9341c82af0907f7583fc1518b3904ded30d4bba3a0d699f8f04b42295505423d34890e4851683992fd45144782b8d0373bd9897327482d8fef304eeb90bb3cc2baa91299fc5de6b92a1443b2a50e3c3445c490f4c387778013fb9e470318f3f182da231923f43fe8b121324410e78fc1f84725711d0f84dff28ef28e499e31024f43c7c294c05a3d16d929e424147e0f699e3c0ed92780c568a1918d1247f108e726e452ed96387c3e3b113ae321cd8e103e8045bb894c418359168ff5ce59c1893be24486c08bbec6379cf92ccae4716c0cdb3e3aa1a9038aa52ffe91202c6186713d4a4444de1342d63cf5511b3565682a955164406548d4faa637a70d8c8e3c6a697c68a5414c0ca7783aba20c56ce7ca3592fbe232ec60a2ae659c0192b50a3136e93c822688f4112c1231e7c953c884b33f11e1f0 0x2b581924c344fe4515022e35a7391d8524845b05cdd640d9d8e23724713195381c3aa5f8cab763cd369245f25181d0d27b633f2619d4503bb90111e82403d00e0d2a4a96090767e576768ffc2c3cee891322a3dbfa9231d457b408c4d1849b960f424e3aacb911b4a4cc428f95c64e0ab909d263f3279312c4416b40ff76060b661363f039bcf11d77849ce4912ad63f8710cf8e24dd771393924084391ce0441e808a11e8596d38e33424d0441440b4498b80fb3644433b8dcf5c47e979258ea3af9b1181105032f8f614e2d65e19f23a3fb301213cc3bfcb11f5f84498a92228447ccc1001d03cf6f91bc944a77310792044f1111598040463908b1848da8122062417c9929eb24a0b68ec90849b750bdb744b42d11ca7244eb513b2b031e6d926f924711993bc7e344b10fb23650f4f90a5fc436280f4cfa484c70f759a46ab99274a8446208ee05c33d5090587e545f29400723af4890a69a3f15b981fea4e10e12a9802fd5010351e4dca98fc6e44e51609cfae3e71791ff9e4d3f88da1e040376139dec40fcd0d9d7c50c5d90a56e48dd091786e460f7956d0e4bed71545ce43b3d9384d82afd70ed9183ac360d782a5d45c1050343b8708ee416598c10e3af63fc079413da464b6123c1e3ff9494f5664378e8ff4464354a9242204b3bb10918e3eb20911f9c4da7e91194a4301f931c443a33610a14c6d120919c7e4e6720ef7e63e6dd9192ba569521011103dfb98ed2b24208093041a3c30617372049665937242416158dfd02442b214a8004ebe790c8783b940146af24c5928f8ba6362e210fcf443b9e91359e3fd0010bb2441cac91fcba3f3040f8c665093695cf6a47a0590fea844e9b10a09643a45916a0e4a114118e2644a4591ead843fcd1162e4441e39148744569f8fecb2437b5912050435619143da46fcb91064242f4911d9c847ee292613a2e5ff137dea47e9e15e124322100d3bcc51ebf9399c65328b92fe7050f0806b3f63cc5e9002c6510cb17a3e43d82b0e0d1039bcc9095f8508410f9c3a32bcc8e534a50c661400324457091a7984b43b91aef63eb2892986a4e60f8f77c8391490ed20c4310a94c57e59b3293a01e4dfca8c25082e78c12c8b652c899296241f9e1902aa655c42974e9a359bf0ffa704ba3b9120aa3471413aa8c3b9ab1415e444c279130704d384110d983d50510e5f053f829578483b0180d0a5a62e521798ec3af060c3d40364d71c9d9e4d10b0bd11222aeb9611f04b60b0e894c445e696872436b0013b47639a62105d904775e8de4fc4714912c64c454510c2d9a2fa3218e87c3ba5816104a31bf50de3903b30217555c51f0f0d3dac386838fdcc237b458da5ec74e9b9402784a21b0d718c2929d1286b05a93693fc2648d540c4eb053a7f97f98a4b1020d38e03aa3491ae804a4408f32a6) 0x42a21107e1e417b68ddd5c44b74947844517cd10d88a30e9c17fe12307a80d16e6590eb989902469170d578643f5c8e328856dba0d231c42e5b13d0022dcbb93528644a369508f4377500f424c412d81197f249c9290bf9e462328fea884233d91a7ec4dee911170a3a5fd908bb0503a592b17e5202e10b2b2455090d4f9a4e0b2932240392c70f2c72455ab90338c44b6b0fe13a4dbcc12bcdc3bd1890fe76425d397f24644cd80fb5e2389a392aae448383928706380668d59e2439d991089a48a630fac7e4625911a7e44050e9029c24b5a8915e72476f810a306484e091327a4a1b90ea870424b691e9e247e5490f3fc40e2991404c5299a912bb24705292828a4d8d58f84123e62b90922e4554e9205624876b9173c24aebc0f542c3def79084624885b92d568468868eece243a59105ce247cee8fbec8401f911daac43d0311932442a9810b8324277a11830a48304908ed645a2212eb9e4249b90503e447ad12b17c403da91408c46eee903f4c47dd810aa4e4005a90af7c45c3b929c5e3b0d99646d21f95117380a5f6a70e9e6a55a54800000320738f08e859516091d3041be097979a24d6c8a09fa648ec132f94424dc1442b645e6397358c2ccfb8ccfd844776165a8e4e63f0bfaf426cba136134455349250da9be4d105ff443848103e964477392528249c8a92391c469b18f05ec4750311de7647d8c9214e6494ee909dd240975903b2849af711e59c3f318101eac44add9186ec4593991d86c3f6938fdb6c450041053e4447df11639a4317d90ed4a441ae0f03c445a2511d07845ab110c30c444f49123ec43284107686469a58fcc00436f711954e4576f1039d043c1d128ffa49bca11a2104f7859069b654e120e62a8428e88f4530322919881c63c9238fd684351e293f4064105a91c87a4a5fa11652440e7d0fad765629892fdc43b7b89096a24a05412173e4cf0390ca5c400f78ede4047c7f111794496118dce82424a494fe7c4835c108d7043acd91cf5c4b3aa125a10409d411b22642b8014a716424e90e7e8045f760de37245179113f943b9228f96045cccc111c563c644918c463666a92394e41b75132bfa52f6a8aef1e49ae691918452cf38f4e884682f0fbd18403d79089ae4a3e5921d22362318f358a4c2e791a062403fd912afa3df5290b3be48f2793b27c42a389129d24297f138f5447fc58f79744034410fb7c44ebb10930e3f27b0fbdb8465a89085e8476540ec18e46051934a4c437cf13c226462591149e24ae618fa026491e60c211c572098f9dda430e011eb4c4ce2110a8da41ed48fc7884c5471120783ebbe8fdb404752211a23441c2f90d39e4b6c690e0b047e441069b44549290b50241a4b91060e440f690c83241779902ee44948392543a44baf1152724412d91209e44f59913ed4443e791af7c)
private def b2_0Ov (i : Nat) : Int := evalNat i fun i => Int.subNatNat (Nat.mod (Nat.shiftRight (b2_0OvW (Nat.div i 372)) (Nat.mul 22 (Nat.mod i 372))) 4194304) 1122790
private def b2_0Q (a b : Nat) : Int := if a < 57 ∧ b < 57 then b2_0Ov (if a ≤ b then b2_0OmTri a b else b2_0OmTri b a) else 0
private lemma b2_0_sym : isSymLoopless 2 0 = true := by decide +kernel
private lemma b2_0_qb : ∀ a < 64, ∀ b < 64, 0 ≤ b2_0Q a b + 1122790 ∧ b2_0Q a b + 1122790 ≤ 4194304 := by decide +kernel
private lemma b2_0_fk : ∀ fk < 1728, b2_0Fk fk ≤ 57 := by decide +kernel
private lemma b2_0_af : (∀ a < 57, b2_0Af a < 57) ∧ (∀ a < 57, b2_0Af (b2_0Af a) = a) := by decide +kernel
private lemma b2_0_fkaut : checkFk2Aut b2_0Fk b2_0Af = true := by decide +kernel
private lemma b2_0_omsw : checkOmSwap2 57 b2_0Af b2_0OmTri = true := by decide +kernel
private lemma b2_0_ov0 : checkOv2Range 57 24 b2_0Vf b2_0Af b2_0OmTri b2_0Ov 0 20 = true := by decide +kernel
private lemma b2_0_ov20 : checkOv2Range 57 24 b2_0Vf b2_0Af b2_0OmTri b2_0Ov 20 40 = true := by decide +kernel
private lemma b2_0_ov40 : checkOv2Range 57 24 b2_0Vf b2_0Af b2_0OmTri b2_0Ov 40 57 = true := by decide +kernel
private lemma b2_0_eval {g : Nat} (hsym : isSymLoopless 8 g = true) :
 (∑ k : Fin 24, ∑ π : Equiv.Perm (Fin 8), F_sos8 (s := 2) (d := 3) rfl (graphOfNat 2 0) (fun G S => b2_0Vf k.val (b2_0Fk (fk2N G (Fin.castLEEmb (by decide)) S))) ((graphOfNat 8 g).comap π)) = evalS2C (2 ^ 55) 1122790 (adj8 0 0 1) b2_0Fk b2_0Q g := by
 have hov : ∀ a < 57, ∀ b < 57, a ≤ b → pairLex (a, b) ≤ pairLex (pairOrd (b2_0Af a) (b2_0Af b)) → b2_0Ov (b2_0OmTri a b) = (∑ k : Fin 24, b2_0Vf k.val a * b2_0Vf k.val b) + (∑ k : Fin 24, b2_0Vf k.val (b2_0Af a) * b2_0Vf k.val (b2_0Af b)) := by
   intro a ha b hb hab hmin
   by_cases h0 : a < 20
   · exact checkOv2Range_sound b2_0_ov0 a (by omega) h0 b hb hab hmin
   by_cases h20 : a < 40
   · exact checkOv2Range_sound b2_0_ov20 a (by omega) h20 b hb hab hmin
   · exact checkOv2Range_sound b2_0_ov40 a (by omega) ha b hb hab hmin
 exact sos8_s2_eval_eq 0 57 24 b2_0_sym (by decide) b2_0Fk b2_0Vf b2_0Af b2_0OmTri b2_0Ov b2_0_fk (fun k _ => by simp [b2_0Vf]) b2_0_af.1 (by simp [b2_0Af]) b2_0_af.2 (checkFk2Aut_sound b2_0_fkaut) (checkOmSwap2_sound b2_0_omsw) hov (2 ^ 55) 4194304 1122790 b2_0_qb (by norm_num) (by norm_num) hsym
private def b2_1FkW (w : Nat) : Nat := evalNat w fun w => (cond (Nat.ble 1 w) 0x228a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a2 0x228a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28898a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a25228a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a24228a28a28a28a28a28a28a28a28a28a28a18a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28888a28a28a28a28a28a28a28a28a28a28a26628a28a28a28a28a28868a20e28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a24e28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a24a28918a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a23e28a28a28a28a28a27228a28a28a28a28a088c8a28a28a28a28a23a288d8a28a28a28a26e289a8a28a28a289f88b7a229d8a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28878a28a28a28a28a28a28a28a28a28a28a26228a28a28a28a28a28858a20a28a28a28a28a28a28a28a28a28a25e28968a25628a28a28848a2062880)
private def b2_1Fk (i : Nat) : Nat := evalNat i fun i => Nat.mod (Nat.shiftRight (b2_1FkW (Nat.div i 1365)) (Nat.mul 6 (Nat.mod i 1365))) 64
private def b2_1VfL (i : Nat) : Int := ti 0x11f97351a9b59760b04030d5daeebc8fccaa732018f1ce3c733d1e9eef4743d276827bba10479be4c17ee96a1e1cec197b52b84c6a0b16ed4789e6e6f61aac93f095225a83126a2ca08677b351c2e20000144e272b96449e9c4e28ce14fcbd3f225eac17ab06d369a11768c5d0096683452d0e849cd0a85589cdaed75317590c86042606b081a9a0eb283aca7b3d84488a322b355e1051aba3d9c9483a85a914a01a2aad475af5a8da743518053383e270b059bd60ad87e341a87e51ab254d48abe156fd6a2c23a8b6335186e56a24d2ed488b891b188da4182e77535d8cd16a5357ce22db5160d674ba5e8d661b0e271279bce5ab0582ad61136aaf1aabc351aa28b12b2c5ecec8a159d8bf6db8dc2e183b8ddaed7f3017abd56b6de0af783f95895562557abd5142193088d33544c966ceda2c85e2f204c8603020a94743a15ed18cb8e330555bc956f268341fe9e75a7a1cba7fbad74b37db91aed16a31188e463b5172ef6a2b57ed474b858eb370bd5350e7c2e152f06a2b160ff7e35186d26b349a8d67dab5c2d466b6da8e58635138c778af96eea53c0590c65db89a8f9703b55ed470b41a0d09534178bc64b398cc68ab85a4c469325b0e66c399d4ea6d33db0cf63b69b4d86d409c0ce6030194ce6cb6595006bb5da4e071be5c6ca68329a0ca6b35974a365a8dbcec5d32dd8f672b85a6d36138586c37036dc4e279b95eeab7bb815af056bc18ac556ba1ace855c055ad680ab174c95b3c9a8df6e3319cd46db35a8ee60351d0da68335b0db653799cb470bd1a8d06d31db0d468ae594ca752e5daed663d19acd65345bee06fb319ade66b7984c271b9db4e762b5dc6da6bb49aed468b45ccd46d369b4e169349aad76935da4da6d365b4d96db6d86d565b55bac761b2d8eba6a345ccc26a35d9cda6db5192df6a35186d472b359ac26db998ae35fb75cccb6a37dd2c264b51b8d26bb45a8d66ab4db2d465b75a8cc6bb51a2cf69331acdc71b15a8c56b38da8d86a349a0d4 9 512 212 i
private def b2_1VfH (i : Nat) : Int := ti 0x34fa506913bf5280004e556b4c85286f135f5287016845283cc58828045f7d05f155e4f25323e45f566c52852c51e45b52452816f5a45bd5bd6165a438a38a68650c30b30b5d816f5efaac5ef6864743cc4743cc6886884f06344d66343a06bc4f04d66bc3be60f5942ca7865284bc5cb48553b52850454c52844160652844a51545933a5f77165914bf4c36d25ba37e52848c58d4965c45284ac52e5115115e252e68a68a5e23b451a51a4cd4ac6233e36235e26b446d6b446d5325324ec43c4f043c2705834ec4f05835154775b548f5c152849b47e5d270e52851553b5285d946f5285e13425754ee4db5625664ea58d57344a4dd5285914c36064bf52855b50144360d52854f3636ed5ab52844460c5284f56815283cf4a548165d5cf3f344160f5264bf62059152856452a4304ec52856447a5e55e55b947a4c24c24e75ee6a26a255656457e50157e4e74d13af4d13af5d25d25585405775404a94e25585774e24974cf42b4a44a44cd42b39e39e5be5ef5025024914cf5694755695be67651e67651e49a49a4ae5715bb57155f50a4ae5bb50a5794d55d151a53652847f5b549b5235283fd65352857b50152854f52d5a65944aa4bc53c51451654157a50f5284a553a4d65ab5284e34e45695693e34e457057059c6004c84c86134e35dd4905dd59c5025715025715fa5fa5755324da53252347e5754da47e5cd4e25bb4e34e35885bb4de4de5145ce57f57f3e24e252d4c752d51451157b51157b59759756454e4a754e4b652c5644a752c590 12 4096 1320 i
private def b2_1Vf (k a : Nat) : Int := if a < 34 then (if k < 19 then b2_1VfL (k * 34 + a) else b2_1VfH ((k - 19) * 34 + a)) else 0
private def b2_1AfF (i : Nat) : Nat := tb 0x2251c79f76069b4185975614524d934c3ce28b0c6088141247100 6 64 i
private def b2_1Af (a : Nat) : Nat := if a < 34 then b2_1AfF a else 34
private def b2_1OmF (i : Nat) : Nat := tb 0x4221f3288cd273129acea731099ce2713789cda6b3499cca1b2d97cc25d3195c3a633097cba5b2c95b85d2eb763a9dae7743761928954aa532893c9dcb26854864724914963f2071c7a390b92c92472290c823ee48f47639098cc6e371a8cc6230e28bc5a2d158a44e25118843e1d0d77432170a84c21e4f97dbf1f4fd7bbe1bcf67a3d5e6fe77c020b0783c1a0b048237e07028140600f07fbf9fafc7dbe9f2f87bb81ecf57a3cde4f1783bddced763add4e97439dcce57238dc4e17037dbcdd67b5db2da6c36daad665b4da2d26837198cd6735192bb61b158cc463b0584b75faf57cbc642e172ba602d166dc6db69b2d86bb59aad469b49a2d067b399acc65b296cc96431d8cc56230d84c1602fd7cbd5e2ed74b95c2dd6cb55a2cd4aad57ac15cb155ab142a953aa14cb25128d48aa4f275409f4dac962b057ab95aac55aa952a853a994aa451a8942a04fa793a9c4d98cd66d371b0de693517cce6533190e06030988d05c2d978ba592d1511a954ba612c9949a51129147a411c9a4522d189243215108741a10ac8123138a05127948984d2112890492394c86442292c7e3e20900783d1b0e06a9a4ca612e964aa51269248a411e8e46a31168a44a210e8642a110657410e902793f201007f3f1f4fa763e1ecf67a3c9dcf0773b1d4e8753a1cce655390dce471138bc6232180cc5a2e118ac522a140d04825130b0401f110843a1e0b0642a1b0c050e06f371b4d86b351a4d06733194c86331184c05f2f174b85b2d164b0571d958aa1c2a14ca4512813c9c4d2612c94492411c8c452210c8441200fc7c3d1e0ec74391c0dc34361a8d06632188c05e2e168b0562a148a04e26128904622108803e1e0e870361a0c8602e160a85018110984c241108040120f070381a0c0502c14090401c1007030180605010140801018080200 9 512 i
private def b2_1OmTri (a b : Nat) : Nat := b2_1OmF (a * (2 * 34 - a - 1) / 2 + b)
private def b2_1Ov (i : Nat) : Int := ti 0x92d40240a683389cc732afc0000012d0143d695067d305bbea51a856330c31e6254c4c1f3d18cdeb371aa4935a08cb930972d6e30098c56741ceef298ead96295a78709020c29a49febca36721470cb20d0cd59a5f074b76366754e8bfc399934a5316b0264b884b9d561d1b9b44346481a48cddcbf9293692b1de035cda4ed6421fd2c032b272906838f309316b71d59bf2470e9ccee6679c378f1ec1a462c9086bb7b9d7ce30b0afae8f898b222e12977a345740620500cd24f9fbdb634d50a5b477cc426c15f6633121b667711ca110516dc8e362fc88444189c3f61974523757a65cfef4ce568978a9c31da985551c0c3c8d1822f72d300c524268cbb6a930a7a36f8ac7c8f78ca5512147342c834a93672cc70ae15cd6231b1142a0de4c87c51b84b0309b725d6b88ef391153f542e58b2792174fd79112447e296c2c6ae624a61fd26f6ea3ba05e77ec1ca77b699dccf2c2ce251238ceae301816e82d9ec4658f58e235017154e2f3c20781fe4bd7591260802b07a45eb718b074017c7f937eb209071e4a4c1b17c5a63521f46a2530ce7f01acfb22bd15e644a1cd7acc9966372befd65f4594d1724937906368d3880bc00ce56d1a97972e569262a588b5406947d7037555e78a53c905909ec7ac3d5b084eb2d0c8a929387402716605ddd80c6d9c1a62d2329a04522640ce41118c64d3429287e3224c03581a983c29c5366aa1d0cb421952c1232ff166d8e1cb4acba00abb2fb1f8547d84c08e01798dd38bb3c6cd7b8c91b79fd8812782ae55dcc4a5b8b967e2b3a9b985843e8cf09023ec82353e14645ea4c276599e973311c6e654a34d06cc191c122edbbe65b184cd2d199d1c9328e54646ab8caee39800c830710e637284bfeff18a281304d68677e64caf1a993c1b327a40657e08c210f19cc25342ec0692a549fc09996b2a307ef862a508e08aa98ee532ef03a664dc4cbefd9972db34a75e630db0d1b77951d4a2efe186fe088b9c579c90ca3216365961b0c617c9891fa2e4bec6451b8cc7de175b12300e90678f74be4b11d620c27b44267e4e4c625c9a96d136a9ec66093cc2793959d3d3502b25cc5bca81fd95b701320f1c4a4924d2439218d20329a7c6f144cc280e95a0f93111a26023b4d8a239a5f012fe1ea6cee08c659119338a2bb4f26d311cc607e974c2c3ba0e25e8cd8b45c9983b2235fe286727acd7f1897a6023b8d1042d0bcbdeef17ef66342890703afcb961717a522365370644d6cc8f1796458338e696 23 8388608 3266788 i
private def b2_1Q (a b : Nat) : Int := if a < 34 ∧ b < 34 then b2_1Ov (if a ≤ b then b2_1OmTri a b else b2_1OmTri b a) else 0
private lemma b2_1_sym : isSymLoopless 2 258 = true := by decide +kernel
private lemma b2_1_qb : ∀ a < 64, ∀ b < 64, 0 ≤ b2_1Q a b + 3266788 ∧ b2_1Q a b + 3266788 ≤ 8388608 := by decide +kernel
private lemma b2_1_fk : ∀ fk < 1728, b2_1Fk fk ≤ 34 := by decide +kernel
private lemma b2_1_af : (∀ a < 34, b2_1Af a < 34) ∧ (∀ a < 34, b2_1Af (b2_1Af a) = a) := by decide +kernel
private lemma b2_1_fkaut : checkFk2Aut b2_1Fk b2_1Af = true := by decide +kernel
private lemma b2_1_omsw : checkOmSwap2 34 b2_1Af b2_1OmTri = true := by decide +kernel
private lemma b2_1_ov0 : checkOv2Range 34 30 b2_1Vf b2_1Af b2_1OmTri b2_1Ov 0 20 = true := by decide +kernel
private lemma b2_1_ov20 : checkOv2Range 34 30 b2_1Vf b2_1Af b2_1OmTri b2_1Ov 20 34 = true := by decide +kernel
private lemma b2_1_eval {g : Nat} (hsym : isSymLoopless 8 g = true) :
 (∑ k : Fin 30, ∑ π : Equiv.Perm (Fin 8), F_sos8 (s := 2) (d := 3) rfl (graphOfNat 2 258) (fun G S => b2_1Vf k.val (b2_1Fk (fk2N G (Fin.castLEEmb (by decide)) S))) ((graphOfNat 8 g).comap π)) = evalS2C (2 ^ 57) 3266788 (adj8 258 0 1) b2_1Fk b2_1Q g := by
 have hov : ∀ a < 34, ∀ b < 34, a ≤ b → pairLex (a, b) ≤ pairLex (pairOrd (b2_1Af a) (b2_1Af b)) → b2_1Ov (b2_1OmTri a b) = (∑ k : Fin 30, b2_1Vf k.val a * b2_1Vf k.val b) + (∑ k : Fin 30, b2_1Vf k.val (b2_1Af a) * b2_1Vf k.val (b2_1Af b)) := by
   intro a ha b hb hab hmin
   by_cases h0 : a < 20
   · exact checkOv2Range_sound b2_1_ov0 a (by omega) h0 b hb hab hmin
   · exact checkOv2Range_sound b2_1_ov20 a (by omega) ha b hb hab hmin
 exact sos8_s2_eval_eq 258 34 30 b2_1_sym (by decide) b2_1Fk b2_1Vf b2_1Af b2_1OmTri b2_1Ov b2_1_fk (fun k _ => by simp [b2_1Vf]) b2_1_af.1 (by simp [b2_1Af]) b2_1_af.2 (checkFk2Aut_sound b2_1_fkaut) (checkOmSwap2_sound b2_1_omsw) hov (2 ^ 57) 8388608 3266788 b2_1_qb (by norm_num) (by norm_num) hsym
private def b4_0Auts : List Nat := [1672,1224,1616,720,1112,664,1665,1217,1553,209,1049,153,1602,706,1546,202,538,90,1091,643,1035,139,531,83]
private def b4_0Fk (i : Nat) : Nat := tb 0xb1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1a3b1b1b1b1b1b1b1b1b1b1b1b1b1b1a4a2b1b1b1b1b1b1b1b1b1b1b1b1b1a6b1a0b1b1b1b1b1b1b1b1b1b1b1b1a7a5a19fb1b1b1b1b1b1b1b1b1b1b1acb1b1b19ab1b1b191b1b1b1b1b1b1adabb1b19b99b1b19290b1b1b1b1b1afb1a9b19db197b194b18eb18bb1b1b0aeaaa89e9c989695938f8d8c8a898887b1b1b1b1b1b1b1b1b1b1b1b1b1b1b18685b1b1b1b1b1b1b1b1b1b1b1b1b1b1848280b1b1b1b1b1b1b1b1b1b1b1b1b183817f7eb1b1b1b1b1b1b1b1b1b1b1b17d7b75736db1b1b1b1b1b1b1b1b1b1b17c7a74726c6bb1b1b1b1b1b1b1b1b1b17977716f6a6866b1b1b1b1b1b1b1b1b17876706e69676564b1b1b1b1b1b1b1b163615b5943413b3923b1b1b1b1b1b1b162605a5842403a382221b1b1b1b1b1b15f5d57553f3d3735201e1cb1b1b1b1b15e5c56543e3c36341f1d1b1ab1b1b1b153514b4933312b291917110f09b1b1b152504a4832302a281816100e0807b1b14f4d47452f2d272515130d0b060402b14e4c46442e2c262414120c0a05030100 8 256 i
private def b4_0Col (w : Nat) : Nat := evalNat w fun w => (cond (Nat.ble 89 w) (cond (Nat.ble 133 w) (cond (Nat.ble 155 w) (cond (Nat.ble 166 w) (cond (Nat.ble 172 w) (cond (Nat.ble 175 w) (cond (Nat.ble 176 w) (cond (Nat.ble 177 w) 0x1f47d1f47d1f47d1f47d1f47d1f47d1f4 0x1f47d21277df4785cd7d217791ff7ca04) 0xf662d856d60e795ee7d5e07a2077a5f3) (cond (Nat.ble 173 w) (cond (Nat.ble 174 w) 0x1999e1a1975a87ea11799d97760478df1 0x23060d856d5f1795ee7e9e07a2077a5f3) 0x1f47d1938e1f4791e47d1e781df87e5ff)) (cond (Nat.ble 169 w) (cond (Nat.ble 170 w) (cond (Nat.ble 171 w) 0x253a361f751ea80e0d7e1ff7cdf87adf2 0x21b971a1976027ea117a5d97760478df1) 0x2cba2a1f751f780e0d7b9ff7cdf87adf2) (cond (Nat.ble 167 w) (cond (Nat.ble 168 w) 0x215c3a80611a584de1779e782e04805ed 0x269ba5856d5fd795ee7d5e07a2077a5f3) 0x1f47d1938e1f4791e47d1e781df87e5ff))) (cond (Nat.ble 160 w) (cond (Nat.ble 163 w) (cond (Nat.ble 164 w) (cond (Nat.ble 165 w) 0x21f55a1f751f180e0d7e5ff7cdf87adf2 0x1f47d1938e1f4791e47d1e781df87e5ff) 0x241765856d5d4795ee7b1e07a2077a5f3) (cond (Nat.ble 161 w) (cond (Nat.ble 162 w) 0x24490a1f751eb80e0d7e1ff7cdf87adf2 0x15b5721f751fa80e0d7a9ff7cdf87adf2) 0x1819261f751f480e0d7a5ff7cdf87adf2)) (cond (Nat.ble 157 w) (cond (Nat.ble 158 w) (cond (Nat.ble 159 w) 0x19a9bebc769ec7be167e9e17c5e27ddf7 0x2073d5a1975d67ea117cdd97760478df1) 0x2aa72e1f751f380e0d7edff7cdf87adf2) (cond (Nat.ble 156 w) 0x1ef55a806117784de171de782e04805ed 0x16f7561f751ef80e0d7d9ff7cdf87adf2)))) (cond (Nat.ble 144 w) (cond (Nat.ble 149 w) (cond (Nat.ble 152 w) (cond (Nat.ble 153 w) (cond (Nat.ble 154 w) 0x16062a1f751f080e0d7d9ff7cdf87adf2 0x19a6f6bc769f97be16771e17c5e27ddf7) 0x1de50680611db84de17b1e782e04805ed) (cond (Nat.ble 150 w) (cond (Nat.ble 151 w) 0x24d692bc769f47be167f5e17c5e27ddf7 0x2227e5417665392dfd859f17ea0f7f9f4) 0x21581da1976507ea1183dd97760478df1)) (cond (Nat.ble 146 w) (cond (Nat.ble 147 w) (cond (Nat.ble 148 w) 0x2c19721f751fc80e0d7e1ff7cdf87adf2 0x20aa9e806120d84de17f1e782e04805ed) 0x18699a1f751f880e0d7cdff7cdf87adf2) (cond (Nat.ble 145 w) 0x1524be1f751ff80e0d7cdff7cdf87adf2 0x19b912bc769f47be167ade17c5e27ddf7))) (cond (Nat.ble 138 w) (cond (Nat.ble 141 w) (cond (Nat.ble 142 w) (cond (Nat.ble 143 w) 0x1f9a4a806127184de1885e782e04805ed 0x24e8aebc769ef7be16831e17c5e27ddf7) 0x22664d41765d692dfd789f17ea0f7f9f4) (cond (Nat.ble 139 w) (cond (Nat.ble 140 w) 0x1d336a806124384de1829e782e04805ed 0x24e5e6bc769fc7be167b9e17c5e27ddf7) 0x22185d41765fb92dfd819f17ea0f7f9f4)) (cond (Nat.ble 135 w) (cond (Nat.ble 136 w) (cond (Nat.ble 137 w) 0x1678b541765ac92dfd74df17ea0f7f9f4 0x1f47d24d791f4a2dd97d233695d27e5e2) 0x1f47d15692df49b9f17d1b6809d77d5dd) (cond (Nat.ble 134 w) 0x2ae872278860d7620e7d61a7adf4821e9 0x2056f69c89a2c77dfa7f22c7e5f77edf5))))) (cond (Nat.ble 111 w) (cond (Nat.ble 122 w) (cond (Nat.ble 127 w) (cond (Nat.ble 130 w) (cond (Nat.ble 131 w) (cond (Nat.ble 132 w) 0x1c489e27885eb7620e7fe1a7adf4821e9 0x16d7adda809f578e397a1f17a1f27d1ec) 0x1d8905a8669db7a1cf7b616789f07c1f7) (cond (Nat.ble 128 w) (cond (Nat.ble 129 w) 0x22e969a6745c3779e57ae057b5e97e9f7 0x1ea71a9c899e877dfa8022c7e5f77edf5) 0x2e2901a6745f8779e57a2057b5e97e9f7)) (cond (Nat.ble 124 w) (cond (Nat.ble 125 w) (cond (Nat.ble 126 w) 0x15f98a676c5f47fdef7d1fc785f379df8 0x1a363227886027620e7be1a7adf4821e9) 0x183825da809e878e3983df17a1f27d1ec) (cond (Nat.ble 123 w) 0x1d3735a8669cd7a1cf79a16789f07c1f7 0x20e895a6745ba779e57ca057b5e97e9f7))) (cond (Nat.ble 116 w) (cond (Nat.ble 119 w) (cond (Nat.ble 120 w) (cond (Nat.ble 121 w) 0x2747d9da809f978e397b1f17a1f27d1ec 0x1ac7de6a7b60571e0b7d5ea7c1d17b5f4) 0x2208d5f6825e7875fe7f5ee7bdec7e600) (cond (Nat.ble 117 w) (cond (Nat.ble 118 w) 0x1af8f9ff89dbc841eb79a11815f17cdf4 0x212709a8669ed7a1cf7ca16789f07c1f7) 0x2088b9f682614875fe779ee7bdec7e600)) (cond (Nat.ble 113 w) (cond (Nat.ble 114 w) (cond (Nat.ble 115 w) 0x1f65c9f6825f9875fe805ee7bdec7e600 0x18d80e3683a1882dde805e8785fc7d1fa) 0x16c89da6745f9779e5792057b5e97e9f7) (cond (Nat.ble 112 w) 0x1cd8c5ff89dcb841eb7ca11815f17cdf4 0x1e07ea36839fa82dde7a5e8785fc7d1fa)))) (cond (Nat.ble 100 w) (cond (Nat.ble 105 w) (cond (Nat.ble 108 w) (cond (Nat.ble 109 w) (cond (Nat.ble 110 w) 0x2996cdab7c1f07d9f878e0980df07b9ef 0x1f498a9c89a0d77dfa7ce2c7e5f77edf5) 0x2bf4f9a6745d6779e57ee057b5e97e9f7) (cond (Nat.ble 106 w) (cond (Nat.ble 107 w) 0x16972e676c5fc7fdef7d1fc785f379df8 0x169561a6745de779e57c2057b5e97e9f7) 0x1bf5bdff89dc8841eb7a611815f17cdf4)) (cond (Nat.ble 102 w) (cond (Nat.ble 103 w) (cond (Nat.ble 104 w) 0x1e47823683a0a82dde7f5e8785fc7d1fa 0x2757d9ab7c1e77d9f881e0980df07b9ef) 0x2846ae676c5fa7fdef7ddfc785f379df8) (cond (Nat.ble 101 w) 0x81895ab7c1e47d9f876a0980df07b9ef 0x1ef822397fa177cde6819f7831ee7edf6))) (cond (Nat.ble 94 w) (cond (Nat.ble 97 w) (cond (Nat.ble 98 w) (cond (Nat.ble 99 w) 0x1bb80627885d67620e7b61a7adf4821e9 0x1747c9da809ef78e397f1f17a1f27d1ec) 0x1d6899a8669fb7a1cf7da16789f07c1f7) (cond (Nat.ble 95 w) (cond (Nat.ble 96 w) 0x224939a6745cc779e57ce057b5e97e9f7 0x26577dda80a0078e39765f17a1f27d1ec) 0x1a18a66a7b5e871e0b7f1ea7c1d17b5f4)) (cond (Nat.ble 91 w) (cond (Nat.ble 92 w) (cond (Nat.ble 93 w) 0x22182df6825c8875fe819ee7bdec7e600 0x1a28ddff89df9841eb77611815f17cdf4) 0x21586da866a1b7a1cf80a16789f07c1f7) (cond (Nat.ble 90 w) 0x209811f6825f5875fe79dee7bdec7e600 0x20375df68260f875fe819ee7bdec7e600)))))) (cond (Nat.ble 44 w) (cond (Nat.ble 66 w) (cond (Nat.ble 77 w) (cond (Nat.ble 83 w) (cond (Nat.ble 86 w) (cond (Nat.ble 87 w) (cond (Nat.ble 88 w) 0x1898e23683a0882dde829e8785fc7d1fa 0x18293da67460b779e5796057b5e97e9f7) 0x1c08a9ff89e08841eb7a211815f17cdf4) (cond (Nat.ble 84 w) (cond (Nat.ble 85 w) 0x1dc8be36839ea82dde7c5e8785fc7d1fa 0x28b8c1ab7c1fb7d9f881a0980df07b9ef) 0x27b7f5da809f378e39801f17a1f27d1ec)) (cond (Nat.ble 80 w) (cond (Nat.ble 81 w) (cond (Nat.ble 82 w) 0x1b379a6a7b5fc71e0b785ea7c1d17b5f4 0x21f909f6825dc875fe795ee7bdec7e600) 0x1b4905ff89dd4841eb83a11815f17cdf4) (cond (Nat.ble 78 w) (cond (Nat.ble 79 w) 0x2d172a6a7b5e871e0b7fdea7c1d17b5f4 0x1f47d208755f4572387d1e488a1e7be04) 0x2828415d77a0174600839f37d5f280dfb))) (cond (Nat.ble 71 w) (cond (Nat.ble 74 w) (cond (Nat.ble 75 w) (cond (Nat.ble 76 w) 0x1d0842277460a7fdd38a5c4871df7a1f4 0x1b8911f6825eb875fe791ee7bdec7e600) 0x1cf8655d779fa74600751f37d5f280dfb) (cond (Nat.ble 72 w) (cond (Nat.ble 73 w) 0x1f47d1c5765f48a21a7d1ca7bddf80df6 0x27d73a70881f9775cb709e37adfe7e1ee) 0x2a1895ff89e19841eb7be11815f17cdf4)) (cond (Nat.ble 68 w) (cond (Nat.ble 69 w) (cond (Nat.ble 70 w) 0x20181e27746047fdd36b5c4871df7a1f4 0x2ae6da70881d8775cb7c1e37adfe7e1ee) 0x1de399b58e629791ca899fa7e9e67b9f5) (cond (Nat.ble 67 w) 0x21069da866a0d7a1cf7ee16789f07c1f7 0x1f55fdf6825ee875fe7a1ee7bdec7e600)))) (cond (Nat.ble 55 w) (cond (Nat.ble 60 w) (cond (Nat.ble 63 w) (cond (Nat.ble 64 w) (cond (Nat.ble 65 w) 0x202839f682623875fe795ee7bdec7e600 0x1907ca3683a1682dde7c9e8785fc7d1fa) 0x1a6621f6825d0875fe81dee7bdec7e600) (cond (Nat.ble 61 w) (cond (Nat.ble 62 w) 0x1b76a55d779f87460081df37d5f280dfb 0x1f47d1c5765f48a21a7d1ca7bddf80df6) 0x276ac670881b8775cb8b9e37adfe7e1ee)) (cond (Nat.ble 57 w) (cond (Nat.ble 58 w) (cond (Nat.ble 59 w) 0x1b3861f682605875fe811ee7bdec7e600 0x1f47d1c5765f48a21a7d1ca7bddf80df6) 0x1c87f55d779de7460079df37d5f280dfb) (cond (Nat.ble 56 w) 0x27881a708820c775cb82de37adfe7e1ee 0x27f75e36839eb82dde7cde8785fc7d1fa))) (cond (Nat.ble 49 w) (cond (Nat.ble 52 w) (cond (Nat.ble 53 w) (cond (Nat.ble 54 w) 0x166b0e70881df775cb7b5e37adfe7e1ee 0x16985e7088234775cb729e37adfe7e1ee) 0x3e893569789db721db85dd3785e87f5ed) (cond (Nat.ble 50 w) (cond (Nat.ble 51 w) 0x15f531a6745e8779e57e2057b5e97e9f7 0x1c45c9ff89de1841eb84611815f17cdf4) 0x1e773e3683a0882dde7b9e8785fc7d1fa)) (cond (Nat.ble 46 w) (cond (Nat.ble 47 w) (cond (Nat.ble 48 w) 0x27e73dab7c2007d9f87ba0980df07b9ef 0x294589ff89e17841eb79a11815f17cdf4) 0x1fe70e27745fb7fdd3889c4871df7a1f4) (cond (Nat.ble 45 w) 0x28e50e70881b9775cb8b5e37adfe7e1ee 0x202a29b58e675791ca6e1fa7e9e67b9f5))))) (cond (Nat.ble 22 w) (cond (Nat.ble 33 w) (cond (Nat.ble 38 w) (cond (Nat.ble 41 w) (cond (Nat.ble 42 w) (cond (Nat.ble 43 w) 0x2836f636839fc82dde821e8785fc7d1fa 0x14d5b67088201775cb6fde37adfe7e1ee) 0x1486967088214775cb821e37adfe7e1ee) (cond (Nat.ble 39 w) (cond (Nat.ble 40 w) 0x39062569789fb721db629d3785e87f5ed 0x23b73dab7c2007d9f881a0980df07b9ef) 0x1ffa79b58e5fc791ca875fa7e9e67b9f5)) (cond (Nat.ble 35 w) (cond (Nat.ble 36 w) (cond (Nat.ble 37 w) 0x1c72569789dc721db841d3785e87f5ed 0x1ec7a225801d2756107e1f07b2037f1f9) 0x1ed7aa9c899af77dfa7862c7e5f77edf5) (cond (Nat.ble 34 w) 0x2d780da67462d779e5826057b5e97e9f7 0x1648f6676c5ee7fdef7c5fc785f379df8))) (cond (Nat.ble 27 w) (cond (Nat.ble 30 w) (cond (Nat.ble 31 w) (cond (Nat.ble 32 w) 0x182879a674635779e57fa057b5e97e9f7 0x1bc7edff89e1a841eb7aa11815f17cdf4) 0x1de89e36839c482dde7b5e8785fc7d1fa) (cond (Nat.ble 28 w) (cond (Nat.ble 29 w) 0x27f905ab7c1ef7d9f885a0980df07b9ef 0x27f876676c5ec7fdef7d1fc785f379df8) 0x8a9bdab7c1ec7d9f87a60980df07b9ef)) (cond (Nat.ble 24 w) (cond (Nat.ble 25 w) (cond (Nat.ble 26 w) 0x1d9422397f9f17cde6775f7831ee7edf6 0x1617a9a67462d779e5816057b5e97e9f7) 0x1ce819ff89df5841eb86e11815f17cdf4) (cond (Nat.ble 23 w) 0x1e578636839d282dde755e8785fc7d1fa 0x29566dab7c1fd7d9f876a0980df07b9ef)))) (cond (Nat.ble 11 w) (cond (Nat.ble 16 w) (cond (Nat.ble 19 w) (cond (Nat.ble 20 w) (cond (Nat.ble 21 w) 0x29e7d9ff89e2b841eb7c611815f17cdf4 0x2017da27745c87fdd3761c4871df7a1f4) 0x2a466e70881e3775cb865e37adfe7e1ee) (cond (Nat.ble 17 w) (cond (Nat.ble 18 w) 0x1e9529b58e5ec791ca72dfa7e9e67b9f5 0x28174236839c582dde7bde8785fc7d1fa) 0x164712708822c775cb6ade37adfe7e1ee)) (cond (Nat.ble 13 w) (cond (Nat.ble 14 w) (cond (Nat.ble 15 w) 0x15caa270881ea775cb85de37adfe7e1ee 0x3cc87d6978a0c721db761d3785e87f5ed) 0x252671ab7c1fd7d9f87ce0980df07b9ef) (cond (Nat.ble 12 w) 0x1e6579b58e573791ca8c1fa7e9e67b9f5 0x5897d69789ed721db979d3785e87f5ed))) (cond (Nat.ble 5 w) (cond (Nat.ble 8 w) (cond (Nat.ble 9 w) (cond (Nat.ble 10 w) 0x1f9a42258020975610735f07b2037f1f9 0x28961a676c5f47fdef7d1fc785f379df8) 0x7d835ab7c1f17d9f87460980df07b9ef) (cond (Nat.ble 6 w) (cond (Nat.ble 7 w) 0x1f7962397f9ec7cde6859f7831ee7edf6 0x22f781ab7c1f37d9f885a0980df07b9ef) 0x20ac09b58e5bf791ca709fa7e9e67b9f5)) (cond (Nat.ble 2 w) (cond (Nat.ble 3 w) (cond (Nat.ble 4 w) 0x66d6978a0d721db745d3785e87f5ed 0x1e76ce25801da756108f5f07b2037f1f9) 0x2109a2397f9dc7cde675df7831ee7edf6) (cond (Nat.ble 1 w) 0x20469a258021b75610739f07b2037f1f9 0x1f47d1ee7c5f47cdf47d1f77d5f07d9f3)))))))
private lemma b4_0_sym : isSymLoopless 4 0 = true := by decide +kernel
private lemma b4_0_aut : autListOk 4 0 b4_0Auts = true := by decide +kernel
private lemma b4_0_eval {g : Nat} (hsym : isSymLoopless 8 g = true) {sc : Int} (hev : evalS4C 0 (fpSubC 0 [0, 1, 2, 3]) b4_0Auts b4_0Fk b4_0Col 1024 13 (-500 : Int) g = some sc) :
 (∑ k : Fin 13, ∑ π : Equiv.Perm (Fin 8), F_sos8 (s := 4) (d := 2) rfl (graphOfNat 4 0) (fun G S => decCol 1024 (-500 : Int) b4_0Col k.val (b4_0Fk (fk4N G (Fin.castLEEmb (by decide)) S))) ((graphOfNat 8 g).comap π)) = sc :=
 sos8_s4_eval_eq 0 1024 13 (-500 : Int) (by decide) b4_0_sym b4_0Auts b4_0_aut b4_0Fk b4_0Col hsym hev
private def b4_1Auts : List Nat := [1672,664,1217,209,1546,538,1091,83]
private def b4_1Fk (i : Nat) : Nat := tb 0x8d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a0c08d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d19fbe8d1a3468d1a3468d1a3458d1a33c8d1a3358d1a3468d1a3448d19ebb8d1a3348d1a3468d1a3438d1a3398cde3338cc23468d1a3428d19d388cda33262bd72d8d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a32c8d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a32b8d194c68d1a3468d1a3468d1a32a8d194278d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3268d1901f8c523468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3258d18f1d8c4e3128d1a3468d1a3248d18e1a8c4630d131a3468d1a3238d18d998c4230c101e3468d1a3228d18c168c3e30b0c101468d1a3218d18b958c3a30a0a0c080 7 128 i
private def b4_1Col (w : Nat) : Nat := evalNat w fun w => (cond (Nat.ble 35 w) (cond (Nat.ble 53 w) (cond (Nat.ble 62 w) (cond (Nat.ble 66 w) (cond (Nat.ble 68 w) (cond (Nat.ble 69 w) (cond (Nat.ble 70 w) 0x407203901c80e407203901c80e407203901c80e407203901c80e407203901c80e407203901c80e407203901c80e407203901c80e407203901c80e407203901c80e 0x407094901c80e4071a4901c80e425203901c8644072038f8a80e4312038e0a8cb4071fa927080e407224101c80e41e9f6901c80f407200901c7dd3eaa10d00e809) 0x5c3a46c97abb353299a91847184a1a29110271e377a4411706b03bca15915686a3daa134fba894400215cfdc85a4032048ff27fb4109fe906480a403a01902080c) (cond (Nat.ble 67 w) 0x561246d6be8374b419a8eb45334a19de12e871e496a2511709cd3bca11915686a4272134fba7883ed215d05c8084032048fe67fb3e99fe8fd480a403a01902080c 0x5f939a101cb2741722c501c6613bba038e787ab4071e01042802478234cf5886e3daa15907080e499212101c7fa3afa1010bc7f040120d501c82640c205901680e)) (cond (Nat.ble 64 w) (cond (Nat.ble 65 w) 0x407094901c80e4071a4901c80e425203901c7b84072038f8a80e3dd2038e0a8cb4071fa8dc880e407224101c80e3ef9f6901c80f407200901c83f3eaa10d00e809 0x714246d6be6ac38619a91847554a1a2913688fe377a54d1706dd451a2bd15686a437213507e89442da15cfdc80640b2048fe47fb3f79fe9064812403a01902080c) (cond (Nat.ble 63 w) 0x614a46c97a5ee3d819a8eb47c64a19de166a8fe4969a2117085e4519d8d15686a3e8213507e788448a15d05c7d540b2048fb67fb4019fe8fd4812403a01902080c 0x309219d01ca32499249d01c84f4392038fa45774071f3d2847ea454a2a10f67db3d0a250fb280e44d1e8101c80c3fe9ee904e8233f0a08901c7f7404a06d00e806))) (cond (Nat.ble 57 w) (cond (Nat.ble 59 w) (cond (Nat.ble 60 w) (cond (Nat.ble 61 w) 0xfa246d6be97048819a91848c74a1a290cd08fe3779b2517093f4519db515686a3d7213507e8943e0a15cfdc81640b20490547fb4169fe9064812403a01902080c 0x24aa46c97a4692db99a91849044a1a290f3671e3779c3117096c3bc9f1915686a433a134fba89440e215cfdc7c240320490467fb3fd9fe906480a403a01902080c) 0x40726e901c80e4072ae090680e42c1f8501c80e4a7203935880e4072038cf69844071f0901c7074071e3100680e4071f8501c7f44071f5d07880e410201d028815) (cond (Nat.ble 58 w) 0x344b9a101c72b45d22c501c8e23bba039188871407228d0429073961f04f5886e3ed2158fc880e3efa12101c79745ea10104a7f03e6a0d501c7f640c205901680e 0x3dea19d01c906442249d01c8184392038fa8aa5407211528480c3b99e190f67db3e5a25108680e3ff1e8101c7c540f9ee90528233eb208901c825404a06d00e806)) (cond (Nat.ble 55 w) (cond (Nat.ble 56 w) 0x3bf9b1501c9525fa91111c87483daa418ffa80e40e1c6114880e4072038e8e7443dda02901c7bf3e020e51b87aa4071fa4f6a7e343920150a480e417a029028811 0x1f9a46c97aa2e43619a8eb48564a19de09ce8fe496a6511707be451a2e515686a426213507e7883c5a15d05c84740b20490827fb40c9fe8fd4812403a01902080c) (cond (Nat.ble 54 w) 0x4c9b9a101c8f13b122c501c73a3bba038eb08714071de5042715396216cf5886e4212158fc880e41ea12101c88545ea100fee7f0427a0d501c7f640c205901680e 0x2ad246d6be7e535a19a8eb4ae94a19de0d5071e4969e2117064f3bc9f5915686a3e72134fba788421215d05c81440320490527fb4249fe8fd480a403a01902080c)))) (cond (Nat.ble 44 w) (cond (Nat.ble 48 w) (cond (Nat.ble 50 w) (cond (Nat.ble 51 w) (cond (Nat.ble 52 w) 0x42fa19d01c7163cc249d01c8044392039090aa54071f5d2848103b9a2590f67db428a25108680e40f1e8101c85740f9ee8fe6823423208901c825404a06d00e806 0x40726e901c80e4072ae173280e42c20ed01c80e367203935880e4072038cf69844071f0901c9154071e3103280e4071f8501c7f44071f5cfc080e410201d028815) 0x3f99b1501c76461b1110e708ac3da9c58f5080e40029e51489504071d40e8e744409202901c85d452a0e4e808044071fa502c7e341a2014f9480e417a029028811) (cond (Nat.ble 49 w) 0x21539a101c4f53f722c501c9bb3bba0391c07ab407227104281a4781d24f5886e433a15907080e375212101c8223afa100f7c7f040d20d501c82640c205901680e 0x505219d01c5ea375249d01c7cd439203909457740721352848324549dd10f67db43da250fb280e3c11e8101c8103fe9ee8fea82341da08901c7f7404a06d00e806)) (cond (Nat.ble 46 w) (cond (Nat.ble 47 w) 0x44e9b1501c6ca21391111c88d43daa41903e80e40e241114880e4072038e8e744430a02901c7bf42e20e51b88724071fa50ce7e33d520150a480e417a029028811 0x4149b1501c8b81f31110e707703da9c590e880e400168d1486cc4072330e8e744405202901c85d3bba0e4e808184071fa500c7e33f42014f9480e417a029028811) (cond (Nat.ble 45 w) 0x4070a4d01c80e4073a1501c80e4d3203901c80e407203908e80e4072039014709407247d01c80e407210d01c80e407214501c7a14071f3501c80e3f0a04906080d 0x4cb193101c1a84961d1d01c8ec4262038f1a8524071fd100a77042b2120ee67b040f233511880e40a1e9101c7b3422a0510f280b40b210d01c7f040da03902680d))) (cond (Nat.ble 39 w) (cond (Nat.ble 41 w) (cond (Nat.ble 42 w) (cond (Nat.ble 43 w) 0x3fe8f0901c7d8326a4713c284135fa6310a480e319a04cfe492a407229d0a883b37a200501c7353f8a03d0088344071f94fcc7fd40ca074fd280e3fb9fb900c813 0x5afa2c960ca2743aa31d2b4b4a457254911c7be4b9a034f548a445aa648f2e7b542a9e80fa28543e020250127da413a0cd04481a40fa03d01283a402201d020807) 0x4b1993101c7863459d1d01c78c4262038f5c7ca4071ecd00a8153e31e58ee67b042f2334f2080e3e29e9101c8053eba05102880b400210d01c82c40da03902680d) (cond (Nat.ble 40 w) 0x48d22c8a2c78f37da31d2b45354572548b3c85e4b9a01cf549043b3a100f2e7b542b1e81096854414a0250127cc3faa0ccfe081a409a03d0127e2402201d020807 0x2efa74d01c8d138b9d14d9a8c642a25550d080e412a004d6082540720fd0de8ab3d39f7901c8634101f6d1427ed4071ec10087f63e7a0b8f9080e402204104480e)) (cond (Nat.ble 37 w) (cond (Nat.ble 38 w) 0x3e08f0901c8663672470c768c735f9a4107680e4f4a4b4fe487a4071ead0a883b44d200501c8e7421203d0308474071f94fe27fd409207506680e3fb9fb900c813 0x650a2c8a2cc4b438231cd849ae4571b28f6c7be3549e4cf5490845aa10cf2e7b54441e80fa27c83e520250267f5413a0cd0da81a408203d02683a402201d020807) (cond (Nat.ble 36 w) 0x40739b501c80e407266501c80e417a03901c90a4072038dfc80e4b1a038fa86bf4072120dfc80e407210501c80e45a9df101c8104071f1101c815402a045008813 0x44e9ac1a8ca4831825e53fe7023b29d912049634332194f568223b920710848463f1a1690188003d421890467d83f72030ffa81c416a02902882a41da06102080f))))) (cond (Nat.ble 17 w) (cond (Nat.ble 26 w) (cond (Nat.ble 30 w) (cond (Nat.ble 32 w) (cond (Nat.ble 33 w) (cond (Nat.ble 34 w) 0x4891ac05acb893cb25e4c3a7ef3b2a2e12ac9633db2268f567b03b91d610848463e6a16901881c3d72188ff27b73f7203104e81c417202901082a41da06102080f 0x80e1a2101c58036e1dc901c9334212038e7a7234071f08f4e86233a9d8116e8124311e78f1c80e41a9de501c7fd40c2098ffa7ec4241f7901c80c41d207101480a) 0x40739b501c80e407266501c80e417a03901c7124072038dfc80e35ca038fa86bf407212123c80e407210501c80e3b39df101c8104071f1101c807402a045008813) (cond (Nat.ble 31 w) 0x3351ac05aca3632ca5e53fe7983b29d911c86b94331f04f567ff4551e49084846465a1690208003cfa18904680141720310a681c405a0290287f241da06102080f 0x2549ac1a8c9933ca25e4c3a7ac3b2a2e125e6b93db1fa4f5689645521a908484648fa16902081c450a188ff2814417203103481c42720290107f241da06102080f)) (cond (Nat.ble 28 w) (cond (Nat.ble 29 w) 0x4df24a901c5ed67922a501c7672e2a03922a6a34071ff52c682f3d1a0e11267973ea9dbd1d680e3b620a101c898431a01d0b67f8401a06d01c8503ffa07503280c 0x42d8f0901c7b64a72470c7675535f9a40fc280e4f49bbcfe47a240721c50a883b3c1200501c8e73ed203d0307d54071f950567fd405207506680e3fb9fb900c813) (cond (Nat.ble 27 w) 0x4d91ac05ac5e64e1a5e53fe8843b29d90e706b9433216cf5681d45522290848463a8a16902080043ea18904681b4172030f9281c408a0290287f241da06102080f 0x3bf9ac1a8c5d44f625e53fe91a3b29d90e349634331edcf567fa3b9200108484641ca16901880043a21890468443f7203103e81c3f7a02902882a41da06102080f))) (cond (Nat.ble 21 w) (cond (Nat.ble 23 w) (cond (Nat.ble 24 w) (cond (Nat.ble 25 w) 0x407281501c80e407159d2de80e2962a8101c80e4c72038ece80e407203901484e40723ed01c7834071e14ecc80e407217d01c8304071f1903080e3eca04d026810 0x19622c960c6a348ea31cd846ba4571b2935485e3549fa8f547d53b3a1e8f2e7b53fc9e810967c842f20250267a73faa0cd0da81a420a03d0267e2402201d020807) 0x3809a2101c53c3819dc901c69242120390768f9407214cf4e8574d3a75d16e8124691e7911c80e3cf9de501c82640220990067ec40e9f7901c81041d207101480a) (cond (Nat.ble 22 w) 0x41a24a901c8643cba2a501c7312e2a0391109794071b392c68c443c9cc11267974141dbce6280e41820a101c8b43dca01d0c07f8411206d01c7cc3ffa07503280c 0x45920d501c6b3238a0a956e82d4b997dd0d880e44322f10a08c340721e90d87b63351f6501c7e23ff9f9d06883940720d10868314252084fee80e400208d02081f)) (cond (Nat.ble 19 w) (cond (Nat.ble 20 w) 0x35c993101c8964c89d1d01c89042620390dc7ca40721a500a8073e32218ee67b03df2334f2080e42b9e9101c8173eba05101080b40e210d01c82c40da03902680d 0x67822c960c97937fa31cd849624571b28ce485e354a0c8f548473b39e88f2e7b54119e810967c83df20250268753faa0ccf5e81a3eda03d0267e2402201d020807) (cond (Nat.ble 18 w) 0x285274d01c7a23aa9d1529ea5a42a1b1d2de80e3fba168d6084c40721050de8ab4369f7901c7b94471f6cef684e4071ec0fc07f640d20b90a880e402204104480e 0x40f8f0901c8444e7a4713c27db35fa630f9480e319a024fe46f24071dd50a883b494200501c735415a03d0087e84071f9506c7fd401a074fd280e3fb9fb900c813)))) (cond (Nat.ble 8 w) (cond (Nat.ble 12 w) (cond (Nat.ble 14 w) (cond (Nat.ble 15 w) (cond (Nat.ble 16 w) 0x38122c8a2c88d490a31d2b4ae745725494fc85e4b9a054f547183b39f70f2e7b53e31e810968543f9a0250128503faa0cd05881a404a03d0127e2402201d020807 0x5b99ac1a8c68944425e4c3a8703b2a2e0dda6b93db20ccf567864551ec908484637ea16902081c3bda188ff2808417203100481c3e720290107f241da06102080f) 0x48d9a2101cae048c9dc901c98a4212038fc28f94071f24f4e7c54d3991516e8123a51e7911c80e43e9de501c7f640220990327ec3ff9f7901c81041d207101480a) (cond (Nat.ble 13 w) 0x3851ac05ac49344325e4c3a82d3b2a2e0d8c9633db1e08f5686c3b92311084846427a16901881c4372188ff28653f72030fea81c3f7202901082a41da06102080f 0x3f424a901c7b8442a2a501c8eb2e2a038f2897940725392c675843ca3b11267973fa1dbce6280e3f620a101c7683dca01cf787f83fd206d01c7cc3ffa07503280c)) (cond (Nat.ble 10 w) (cond (Nat.ble 11 w) 0x407281501c80e407159cd5a80e29615f101c80e3472038ece80e407203901484e40723ed01c8994071e1516c80e407217d01c8304071f1900880e3eca04d026810 0x40aa0d501c84328b20a8aca6e54b9a89507280e3cb26c50a07a24071df90d87b64179f6501c83a3f71f9cfd07f740720d10b2831414208504a80e400208d02081f) (cond (Nat.ble 9 w) 0x343193101ce743781d1d01c730426203911e85240720a100a8ac42b1f50ee67b03ff233511880e4041e9101c869422a050f4680b403210d01c7f040da03902680d 0x25ea2c960c5f53d3a31d2b44d24572548f1c7be4b9a03cf5477845a9a28f2e7b53e39e80fa285442e2025012842413a0ccff481a3fea03d01283a402201d020807))) (cond (Nat.ble 4 w) (cond (Nat.ble 6 w) (cond (Nat.ble 7 w) 0x51ea74d01c74b4829d14d9a75642a2554f6880e412a06cd607f74071f750de8ab43a9f7901c8633fe1f6d14282f4071ec10307f6426a0b8f9080e402204104480e 0x1bda2c8a2c3d13d6231cd8466e4571b290cc7be354a224f5471445a9f64f2e7b53ca1e80fa27c84292025026827413a0ccf5e81a406203d02683a402201d020807) (cond (Nat.ble 5 w) 0x1a2101ca9c4a01dc901c6e942120391be7234072168f4e7ba33aa2f116e8123dd1e78f1c80e3f39de501c81f40c209903e7ec3ea1f7901c80c41d207101480a 0x32f24a901ca2f19522a501c8b52e2a038e0e6a3407207d2c67ed3d19f911267974239dbd1d680e45820a101c784431a01cf827f840ca06d01c8503ffa07503280c)) (cond (Nat.ble 2 w) (cond (Nat.ble 3 w) 0x3b520d501c9695d5a0a956e7ef4b997dcf6080e4431d810a07594071e890d87b64d91f6501c7e240e9f9d0687e340720d0fb28313e92084fee80e400208d02081f 0x589274d01c87a4639d1529e5c242a1b1cd5a80e3fb9f08d607d04071f6d0de8ab3d79f7901c7b93c71f6cef67ce4071ec10787f640120b90a880e402204104480e) (cond (Nat.ble 1 w) 0x403a0d501c7d958320a8aca9374b9a894fc680e3cb19ad0a087a40722790d87b63f69f6501c83a4171f9cfd082540720d0f868313fa208504a80e400208d02081f 0x4071d7d01c80e4071d8501c80e404203901c80e40720391f080e4072038fc08204071fcd01c80e407211901c80e4071f9501c90f4071fad01c80e4129ff104e80a))))))
private lemma b4_1_sym : isSymLoopless 4 33622020 = true := by decide +kernel
private lemma b4_1_aut : autListOk 4 33622020 b4_1Auts = true := by decide +kernel
private lemma b4_1_eval {g : Nat} (hsym : isSymLoopless 8 g = true) {sc : Int} (hev : evalS4C 33622020 (fpSubC 33622020 [0, 1, 2, 3]) b4_1Auts b4_1Fk b4_1Col 8192 40 (-2062 : Int) g = some sc) :
 (∑ k : Fin 40, ∑ π : Equiv.Perm (Fin 8), F_sos8 (s := 4) (d := 2) rfl (graphOfNat 4 33622020) (fun G S => decCol 8192 (-2062 : Int) b4_1Col k.val (b4_1Fk (fk4N G (Fin.castLEEmb (by decide)) S))) ((graphOfNat 8 g).comap π)) = sc :=
 sos8_s4_eval_eq 33622020 8192 40 (-2062 : Int) (by decide) b4_1_sym b4_1Auts b4_1_aut b4_1Fk b4_1Col hsym hev
private def b4_2Auts : List Nat := [1672,1224,1665,1217,538,90,531,83]
private def b4_2Fk (i : Nat) : Nat := tb 0xbaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaeba9baebaebaebaebaebadbaeba8baeba4baebaebaebacbaeba7baeba3baebaebaebabbaeba6baeba2b9fbaebaebaabaeba5baeba181e75cbaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaeb9bbaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaeb9abaeb99baebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaeb98baeb93baeb8ebaebaebaeb97baeb92baeb8d26ebaebaeb96baeb91baeb8c207baebaeb95baeb90baeb8b1840aebaeb94baeb8fbaeb8a143040 6 64 i
private def b4_2Col (w : Nat) : Nat := evalNat w fun w => (cond (Nat.ble 23 w) (cond (Nat.ble 35 w) (cond (Nat.ble 41 w) (cond (Nat.ble 44 w) (cond (Nat.ble 45 w) (cond (Nat.ble 46 w) 0x5762bb15d8aec5762bb15d8aec5762bb15d8aec5762bb15d8aec5762bb15d8aec5762bb15d8aec 0x5762bb15d8aec73d2bb15d8aec5762a3d5d8aec57625215d8b3857627a95d8ab958e2ba15d8ae9) 0x588aa60b78e9d4ee3b5d908bf35782e2d2a49595e42e35616b235902a6562aadd58c2c255e6aef) (cond (Nat.ble 42 w) (cond (Nat.ble 43 w) 0x563ad00b7873b4ee1c059089e55782e2d90c9595082e35616b235902a6562aadd58c2c255e6aef 0x5762bb1b96aec434abb1420aec6b8a6395d8abc5762dc5696afb5e0aa79518aba56eac29634ae3) 0x5762bb12baaec2ababb1ee0aec5782cb55d8aa65762a412aea8355baaf15eeb3956fab5d60aae6)) (cond (Nat.ble 38 w) (cond (Nat.ble 39 w) (cond (Nat.ble 40 w) 0x536367a0386464ee23092a8af35742e2d504c7f5e42e3559ab2355c2a65586add58c2c255caaef 0x978bac95d8ccf71228415d8c12576286590eaec5cb2cc95d8a7b5762c695d8b2e583abfd5d8ae7) 0x495a5055d89bf71221895d8b4c5762865164aec4f32cc95d8a7b5762c695d8b2e583abfd5d8ae7) (cond (Nat.ble 36 w) (cond (Nat.ble 37 w) 0x846b27d1e6c5045d1e2d760c574b62d3d3b0d0b5cf2851620a9b5a92c7d612abe5802be15eeaef 0x5b620ea038f924ee34592a8ae55742e2d6acc7f5082e3559ab2355c2a65586add58c2c255caaef) 0x656b25d5d8c1971235d95d8a8c5762865a4caec5f92cc95d8a7b5762c695d8b2e583abfd5d8ae7))) (cond (Nat.ble 29 w) (cond (Nat.ble 32 w) (cond (Nat.ble 33 w) (cond (Nat.ble 34 w) 0x1739c995d89097122f215d89c657628652a2aec5212cc95d8a7b5762c695d8b2e583abfd5d8ae7 0x2a5a4e51e698845d39357609814b62d3d800d0b51d2851620a9b5a92c7d612abe5802be15eeaef) 0x5762bb101aaec434abb1790aec433a6395d8b1c5762dc551aafb50baa79698aba56eac2957cae3) (cond (Nat.ble 30 w) (cond (Nat.ble 31 w) 0x5762bb18f6aec2ababb0cd0aec5742cb55d8b325762a41902a83590aaf15c2b3956fab5d5a6ae6 0x93ebd5d9cae0c45d27b145093d6362d3d29e8cd5352851590a9b5432c7d59eabe5802be15c2aef) 0x1ad9a059ca7cc45d2fb1450c9b6362d3d9128cd5b72851590a9b5432c7d59eabe5802be15c2aef)) (cond (Nat.ble 26 w) (cond (Nat.ble 27 w) (cond (Nat.ble 28 w) 0x5762bb15d8aec4ababb15d8aec5761ce55d8aec5762fd55d8a76576290d5d8aeb5a92ad15d8ae7 0x5762bb1520aec55e2bb1266aec5f32de55d8c135762e79548a0b4ca2e695f0b19569aba1612afb) 0x5cead0d6cc7285a2a6ad7c48ca54c29f1758a7955aaac972aac6539ad4168cac9577ab915e2ae1) (cond (Nat.ble 24 w) (cond (Nat.ble 25 w) 0x4c0af9d5c4d765f0308122cbd044db1c95d09d154a2b996e0b59564acdd584b00581abb55feae7 0x51daa556cceb05a2b0b57c4d0e54c29f1458a79591aac972aac6539ad4168cac9577ab915e2ae1) 0x5762bb15d8aec427abb15d8aec5762a7d5d8aec5762bd15d8c9e5762eb95d8b8058f2b515d8af1)))) (cond (Nat.ble 11 w) (cond (Nat.ble 17 w) (cond (Nat.ble 20 w) (cond (Nat.ble 21 w) (cond (Nat.ble 22 w) 0x1fd5f3aeaa67a19eda18b5847125f95e6abe5edac61558b56581abe55e2ad755a2b995e2aed 0xaec378df3a72e67a3d75a18a8047125f95caabe4feac61558b56581abe55e2ad755a2b995e2aed) 0x5762bb0f86aec68fabb1cfeaec56e32515d8c195762be182aaaf5512c69448a63578ab615d6ae5) (cond (Nat.ble 18 w) (cond (Nat.ble 19 w) 0x5762bb1c54aec5852bb1ceaaec63a20b15d8b0357627857eeafe575acc177eadd5792bf15deafb 0x242b810c7674567a310d1989d967b25f9484b1a5e02c61658b5656aabe55cead755a2b995ceaed) 0xaaa8be55d87cc55a28995d8b575762e595e2aec5b7ad115d8b035762a315d8ab7563ab955d8af4)) (cond (Nat.ble 14 w) (cond (Nat.ble 15 w) (cond (Nat.ble 16 w) 0x54132015d895555a203d5d89d55762e5953caec5642d115d8b035762a315d8ab7563ab955d8af4 0x68db17d98695d685a5099ccabb5aa2e7d3f0a615e0ab155f8ac455a2a89488b0758b2b755caaf6) 0x62ba7c55c48625f026e122ca0844db1c95e09d15a22b996e0b59564acdd584b00581abb55feae7) (cond (Nat.ble 12 w) (cond (Nat.ble 13 w) 0x8a99f50c76e9367a2655198bff67b25f972cb1a50c2c61658b5656aabe55cead755a2b995ceaed 0x5ab25615d8c8355a37255d8c035762e59674aec5882d115d8b035762a315d8ab7563ab955d8af4) 0x41cb7d5d8e0c55a2ec95d8a815762e595ceaec534ad115d8b035762a315d8ab7563ab955d8af4))) (cond (Nat.ble 5 w) (cond (Nat.ble 8 w) (cond (Nat.ble 9 w) (cond (Nat.ble 10 w) 0x45ea5e5986c7b685b2599ccb1d5aa2e7d7c0a6150bab155f8ac455a2a89488b0758b2b755caaf6 0x5762bb1690aec55e2bb194aaec4f92de55d89c55762e79668a0b6222e695c0b19569aba159eafb) 0x618a5f14e4e2f5a2b1293ec6e45a029f1720b5f5d1aac9486ac65b2ad41524ac9577ab915ceae1) (cond (Nat.ble 6 w) (cond (Nat.ble 7 w) 0x4cc37055ec9d95f02851984ca769eb1c997cc075572b994d0b59587acdd62cb00581abb55b2ae7 0x4d3b1714e47a95a2a6393ecef45a029f1490b5f51aaac9486ac65b2ad41524ac9577ab915ceae1) 0x5762bb1c2aaec68fabb0eb2aec57e32515d89bf5762be1386aaf59b2c69768a63578ab615daae5)) (cond (Nat.ble 2 w) (cond (Nat.ble 3 w) (cond (Nat.ble 4 w) 0x5762bb0f5caec5852bb0ec6aec4b220b15d8ad557627853c2afe576acc1432add5792bf15d2afb 0x5b3a8fd22aeda68598111e4a015422e7d776b7754a2b155b8ac45922a89728b0758b2b755e6af6) 0x620205d5ecbff5f02f1198493169eb1c9234c075952b994d0b59587acdd62cb00581abb55b2ae7) (cond (Nat.ble 1 w) 0x538ae6522a6fe685bf511e4bd75422e7d43ab775a22b155b8ac45922a89728b0758b2b755e6af6 0x5762bb15d8aec643abb15d8aec57630495d8aec57628855d8aa157627d55d8bc8548abd95d8ae4)))))
private lemma b4_2_sym : isSymLoopless 4 50531340 = true := by decide +kernel
private lemma b4_2_aut : autListOk 4 50531340 b4_2Auts = true := by decide +kernel
private lemma b4_2_eval {g : Nat} (hsym : isSymLoopless 8 g = true) {sc : Int} (hev : evalS4C 50531340 (fpSubC 50531340 [0, 1, 2, 3]) b4_2Auts b4_2Fk b4_2Col 8192 24 (-2796 : Int) g = some sc) :
 (∑ k : Fin 24, ∑ π : Equiv.Perm (Fin 8), F_sos8 (s := 4) (d := 2) rfl (graphOfNat 4 50531340) (fun G S => decCol 8192 (-2796 : Int) b4_2Col k.val (b4_2Fk (fk4N G (Fin.castLEEmb (by decide)) S))) ((graphOfNat 8 g).comap π)) = sc :=
 sos8_s4_eval_eq 50531340 8192 24 (-2796 : Int) (by decide) b4_2_sym b4_2Auts b4_2_aut b4_2Fk b4_2Col hsym hev
private def b4_3Auts : List Nat := [1672,1616,139,83]
private def b4_3Fk (i : Nat) : Nat := tb 0xddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb765ddbb76eddbb76eddbb76eddbb764ddbb76eddbb76eddbb76edd9f763ddbb76eddbb76eddbb76edd9b762ddbb76eddbb76eddbb76bddbb75fddbb757ddbb76eddbb76addbb75eddbac56ddbb76eddb7769dd8775ddd6b754dd4776eddb3768dd8375cb766ad3a5427ceddbb76eddbb76eddbb76eddbb76edd3776eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76edd3374bddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76edd2b748dd1b76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76edd27747dd17744ddbb76eddbb76edd0f73fdccf72f47bb76eddbb76edd0b73edccb72e448776eddbb76edd0773ddcc772d4078e6eddbb76edd0373cdcc372c3e74d9addbb76edcef737dcaf727325c88f13bb76edceb736dcab726305880e101f76edce7735dca77252a4c68b0c1016edce3734dca3724284860a0a0c080 7 128 i
private def b4_3Col (w : Nat) : Nat := evalNat w fun w => (cond (Nat.ble 55 w) (cond (Nat.ble 83 w) (cond (Nat.ble 97 w) (cond (Nat.ble 104 w) (cond (Nat.ble 107 w) (cond (Nat.ble 109 w) (cond (Nat.ble 110 w) 0x60b60b60b60b60b60b60b60b60b60b60b60b60b60b60b60b60b60b60b60b60b60b60b60b60b60b60b60b60b60b 0x8b6a0f60b4124d49da5e460b68a5bc42060b6317d05a061060b66b6165ed5e15b660b63a5f260460560d5f7612) (cond (Nat.ble 108 w) 0x32a5ad60b52c6424215aa60b7295ee6c760b59f68c52e57560b58958d5345ca62b5785d462a5fa5f5613618601 0x5f960b7b08fe5a860b60b60b60b6f859560b4e460b60b5e060b6f660e61d60b60b5ff5f059760362960b616618)) (cond (Nat.ble 105 w) (cond (Nat.ble 106 w) 0x4234444107195237b57896116e05f361661a67454c6f952c6555f26346095b95f464f5f76155fc60d61260a61f 0x18041fb3534c59a5987735c18025cc5b24fd5ee61062b5bb65d5f06526a86795f15f75e160960c5df61460e608) 0x69b7fc7e884642a4d175773a6d95955e46da6d061c4e56486406246655f163662d6145ed5f46245f860160f5ff)) (cond (Nat.ble 100 w) (cond (Nat.ble 102 w) (cond (Nat.ble 103 w) 0x5f960b4668fe5a860b60b60b60b6f859560b4e460b60b5e060b6f660e61d60b60b5ff5f059760362960b616618 0x4234448067195237b57896056e05f36165fc67454c6f952c5c15f26346095b95f464f5f76155fc60d61260a61f) (cond (Nat.ble 101 w) 0x8b620760b4124d423c63260b58c5bc42060b63144667661060b66b6165ed63566060b63a5f26046056095f7612 0x6c793e60b7b34f16fc68760b5ca54c5f160b6f66f066e5b060b66f5f55c76596585f45ff5dc5f05f761f60e606)) (cond (Nat.ble 98 w) (cond (Nat.ble 99 w) 0x1807f70e134c59a67e4a35c14145cc5b24fd5ee6065eb5bb65d5f06526a859d6255f75e160960c5df60260e608 0x43d6746b65f95997fe4de6fa62b70d6df5f457956363e6cc6d66085b562b62e59f5e961e5d65ed607618608601) 0x18041f0e134c59a5987736558025cc5b27195ee61062b5bb5b95f06526a86795f15f75e160960c5df61460e608))) (cond (Nat.ble 90 w) (cond (Nat.ble 93 w) (cond (Nat.ble 95 w) (cond (Nat.ble 96 w) 0x69b7fc42e84642a4d17574dc6d95955e453c6d061c4e56485d66246655f163662d6145ed5f46245f860160f5ff 0x1807f7b3534c59a67e4a36554145cc5b27195ee6065eb5bb5b95f06526a859d6255f75e160960c5df60260e608) (cond (Nat.ble 94 w) 0x43d6745605f95997fe4de51c62b70d6df62257956363e6cc5406085b562b62e59f5e961e5d65ed607618608601 0x62660b60babc36760b60b60b60b7a778060b56760b60b63360b52b6ad5ad60b60b62d67c6006145c360b62f5fc)) (cond (Nat.ble 91 w) (cond (Nat.ble 92 w) 0x43a67060b5b33e483a7c560b7fc6b649960b4617a055968460b58169e5d35ab62067662860c6126225ef6035ff 0x32a66960b52c6427f566c60b4ed5ee6c760b59f58a6e857560b58958d53464c5eb5785d462a5fa5f5603618601) 0x6c72d860b7b34f151a58f60b64c54c5f160b6f65265a85b060b66f5f55c75bd5be5f45ff5dc5f05f75f760e606)) (cond (Nat.ble 86 w) (cond (Nat.ble 88 w) (cond (Nat.ble 89 w) 0x63a60b60b6ee85860b60b60b60b4a450060b56060b60b7aa60b5ac63755560b60b60558a65d5ee5f360b63a61f 0x4237d280671952346148d6115365f361661a6746ca51d52c6555f263460965d62264f5f76155fc60d60460a61f) (cond (Nat.ble 87 w) 0x4237d241071952346148d6055365f36165fc6746ca51d52c5c15f263460965d62264f5f76155fc60d60460a61f 0x61b60b60b38478e60b60b60b60b5465b560b58860b60b4e460b5b15f766a60b60b63f66961a5da60060b5fb5f8)) (cond (Nat.ble 84 w) (cond (Nat.ble 85 w) 0x69b41a42e84642a7454bf73a53d5955e46da6d05fa7316486406246655f15e05e96145ed5f46245f861560f5ff 0x43d5a25605f95994187386fa5eb70d6df5f45796b35d86cc6d66085b562b5e86775e961e5d65ed6075fe608601) 0x5cc60b60b55a40360b60b76a60b5ed5d57256bc60b60b6fd5fa5ff68b5e760b60b5d166164a63360760b61061d)))) (cond (Nat.ble 69 w) (cond (Nat.ble 76 w) (cond (Nat.ble 79 w) (cond (Nat.ble 81 w) (cond (Nat.ble 82 w) 0x69b41a7e884642a7454bf4dc53d5955e453c6d05fa7316485d66246655f15e05e96145ed5f46245f861560f5ff 0x43d5a26b65f959941873851c5eb70d6df6225796b35d86cc5406085b562b5e86775e961e5d65ed6075fe608601) (cond (Nat.ble 80 w) 0x5cc60b60b55a40360b60b4ac60b5ed5d54f16bc60b60b6fd61c5ff68b5e760b60b5d166164a63360760b61061d 0x43a5a660b5b33e43dc45160b41a6b649960b4614766bd68460b58169e5d366b5f667662860c6126226276035ff)) (cond (Nat.ble 77 w) (cond (Nat.ble 78 w) 0x83860b60b29f34260b60b60b60b50d7ab60b45c60b60b5fc60b6d15e45a360b60b6305f16476515e060b5d261a 0x6684ac60b5034d880162560b6355df53d60b6416bc5b36db60b5a758468369e69360d6296235f2611624613604) 0x7e57ae8534346ab4965a85806606ca5d86835dc64c6db59a6fe5ee6556496285eb5e26495cc5fa60d603610611)) (cond (Nat.ble 72 w) (cond (Nat.ble 74 w) (cond (Nat.ble 75 w) 0x46f55764f6886176d665367061556669f69f60b5c45345e66376085e062960c60764e64e63060362860e612603 0x7e57ae3c34346ab4965a86966606ca5d85935dc64c6db59a5185ee6556496285eb5e26495cc5fa60d603610611) (cond (Nat.ble 73 w) 0x53373d60b7898989385ec60b5545ff66860b5ed50664765560b6996096ae62268960561c6266455f85dd61861b 0x60c64d60b69b5796707fa60b5576b06b360b57f5b756a6c860b6375ee6015e363164d61461b5ee5e662e5ff61a)) (cond (Nat.ble 70 w) (cond (Nat.ble 71 w) 0xae536c6dc6024bb60a76e68151e66164f5e767c7086ff6905fe5a458962362f62f60561561d60d6175de607612 0x46f5575c76886176d66535a661556669f57760b5c45345e65df6085e062960c60764e64e63060362860e612603) 0xae536c53a6024bb60a76e59551e66164f62f67c7086ff6906185a458962362f62f60561561d60d6175de607612))) (cond (Nat.ble 62 w) (cond (Nat.ble 65 w) (cond (Nat.ble 67 w) (cond (Nat.ble 68 w) 0x6b884e60b4043c765c71c60b6d36ec7c860b6cb4ad5d350f60b63067d61064067c5bb59c6475f164661e60b605 0x62060b60b6055b860b60b60b60b70c68360b5ef60b60b57d60b5fc63865760b60b6885d95da61364d60b5fe612) (cond (Nat.ble 66 w) 0x7807c560b56c6586c96f160b66966c57860b6935ab5be60360b6bd5d35f55ba65960b60c6195cf5dd5e75fc609 0x8918915034887474e97c773c49f6616595b65b86235f563265f5f35f16386345bb6575e162760b6035f9612602)) (cond (Nat.ble 63 w) (cond (Nat.ble 64 w) 0x61659852e77957f6f85b663a57b5465765405695885ae6026046645f166965260f5ec6096586036155fa60960b 0x89138571348874772d44f73c7776616595b65b85f362163265f5f35f16385e265b6575e162760b60361d612602) 0x6243fa5ba79662058f61e6626e15206445e557162467d5a35e86506595fc5e95f35e466f6415f161f61661360c)) (cond (Nat.ble 58 w) (cond (Nat.ble 60 w) (cond (Nat.ble 61 w) 0x71060b60b80d6a960b60b68660b70a4ec6885ab60b60b52065664558e61a60b60b5d55fb66063261260b60e5ed 0x8018326383507d656f59272b47e69860d5706295fd6056a56a76616a35d95d46495cb61960e606619611615604) (cond (Nat.ble 59 w) 0x8918917134887474e97c74da49f6616596605b86235f56325b75f35f16386345bb6575e162760b6035f9612602 0x6165986e877957f6f85b65dc57b5465766d65695885ae6026126645f166965260f5ec6096586036155fa60960b)) (cond (Nat.ble 56 w) (cond (Nat.ble 57 w) 0x8131c460b89c7b167475560b66c49e75460b5874ee4cb64d60b61162d6665e35e45826085cc62e6055f05ff60a 0x74ec1660b6885fa75667660b5dc6af59560b71e5a35be58b60b6645d86686395f963061362c5ff5f760f626612) 0x91060b84c5e15eb60b60b60b60b56256960b54f60b60b58460b5db6435d960b60b5ce5dd63f60a5f560b60060a))))) (cond (Nat.ble 27 w) (cond (Nat.ble 41 w) (cond (Nat.ble 48 w) (cond (Nat.ble 51 w) (cond (Nat.ble 53 w) (cond (Nat.ble 54 w) 0x7324366344966bc5c15ef5d05aa5946825ef6206415bf5b066e5d36456216d564b62762a61d61b5f562160a60f 0x3495c92a15847034cd5fe6ad60a7ab63575663e5f95c464063d6a960959757967a63360563662161060960560d) (cond (Nat.ble 52 w) 0x31b1fe1786d47477396d78813d35a86086016af6685b16534df5c16006085de6115e564161360a6256225f8613 0x89138550348874772d44f4da7776616596605b85f36216325b75f35f16385e265b6575e162760b60361d612602)) (cond (Nat.ble 49 w) (cond (Nat.ble 50 w) 0x6243fa65c79662058f61e5b46e152064463157162467d5a362e6506595fc5e95f35e466f6415f161f61661360c 0x91060b3ca5e15eb60b60b60b60b56256960b54f60b60b58460b5db6435d960b60b5ce5dd63f60a5f560b60060a) 0x7324365e24966bc5c15ef6465aa5946826276206415bf5b05a85d36456216d564b62762a61d61b5f562160a60f)) (cond (Nat.ble 44 w) (cond (Nat.ble 46 w) (cond (Nat.ble 47 w) 0x813a5260b89c7b15a24c160b5aa49e75460b58772874b64d60b61162d6666336325826085cc62e6056265ff60a 0x6614ab60b6346ee6c137160b6e075669d60b6096c05e354360b5ef5ac5b45b966a60a6a56216075e1637605616) (cond (Nat.ble 45 w) 0x34964d9755847037496186ad60c7ab63575663e61d65264063d6a960959769d59c63360563662161060d60560d 0x3937e57c850b5e65e685192b5bc59456b5e76365fc6b561b67d61e5995e15dd60e5d96045e961860764760f612)) (cond (Nat.ble 42 w) (cond (Nat.ble 43 w) 0x71060b60b80d6a960b60b59060b70a4ec58e5ab60b60b5205c064558e61a60b60b5d55fb66063261260b60e5ed 0x8018325de3507d656f5924eb47e69860d6a66295fd6056a556f6616a35d95d46495cb61960e606619611615604) 0x3495c99755847034cd5fe56960a7ab6354c063e5f95c46405d96a960959757967a63360563662161060960560d))) (cond (Nat.ble 34 w) (cond (Nat.ble 37 w) (cond (Nat.ble 39 w) (cond (Nat.ble 40 w) 0x31b1fea9e6d47477396d73953d35a86086156af6685b16537375c16006085de6115e564161360a6256225f8613 0x34964d2a158470374961856960c7ab6354c063e61d6526405d96a960959769d59c63360563662161060d60560d) (cond (Nat.ble 38 w) 0x3937e544e50b5e65e68512eb5bc59456b62f6365fc6b561b59961e5995e15dd60e5d96045e961860764760f612 0x67060b60b60583860b60b60b60b6f24f260b5f960b60b54460b4785f25d060b60b5e75e85f465163760b606624)) (cond (Nat.ble 35 w) (cond (Nat.ble 36 w) 0x5964d260b6ba7f658861760b51542a63460b66e67248e6a060b5fe63d5b15f154a6535ee5ec5db61861c5f45ff 0x66876a60b5034d84155f160b5e15df53d60b64155a6636db60b5a758468357858360d6296235f26115f2613604) 0x78045160b56c65854d52560b5ad66c57860b69366b65860360b6bd5d35f565c5bd60b60c6195cf5dd62f5fc609)) (cond (Nat.ble 30 w) (cond (Nat.ble 32 w) (cond (Nat.ble 33 w) 0x5bc60b60b5f261860b60b60b60b66e5c260b58060b60b63c60b61c5a662260b60b6275ed60b64363060b60a5fe 0x7e54683c34346ab78066e5805b66ca5d86835dc5ca53b59a6fe5ee6556495ee62b5e26495cc5fa60d613610611) (cond (Nat.ble 31 w) 0x61667e6e877957f51e66063a69b54657654056968e6686026046645f16695c46075ec60965860361561c60960b 0x62481c65c7966206875f86625355206445e55715f25995a35e86506595fc62d6235e466f6415f161f60061360c)) (cond (Nat.ble 28 w) (cond (Nat.ble 29 w) 0x60a60b60b6bf78660b60b6c860b5f55f46d670e60b60b5ef68261d6285f860b60b6756395f16395fa60b5fe5e9 0x46f6bf5c76886175405c367060156669f69f60b6526e25e66376085e062960a60f64e64e630603628608612603) 0x8013e45de3507d66a768472b79869860d5706296196116a56a76616a35d96425cd5cb61960e606619605615604)))) (cond (Nat.ble 13 w) (cond (Nat.ble 20 w) (cond (Nat.ble 23 w) (cond (Nat.ble 25 w) (cond (Nat.ble 26 w) 0x62260b60b64351e60b60b72660b5a965a6ae60560b60b5a659a60360a63060b60b5a06115db62460060b5fb604 0x7e54688534346ab78066e6965b66ca5d85935dc5ca53b59a5185ee6556495ee62b5e26495cc5fa60d613610611) (cond (Nat.ble 24 w) 0x61667e52e77957f51e6605dc69b5465766d656968e6686026126645f16695c46075ec60965860361561c60960b 0x62481c5ba7966206875f85b45355206446315715f25995a362e6506595fc62d6235e466f6415f161f60061360c)) (cond (Nat.ble 21 w) (cond (Nat.ble 22 w) 0x60a60b60b6bf78660b60b54e60b5f55f454070e60b60b5ef59461d6285f860b60b6756395f16395fa60b5fe5e9 0x5334d960b7898982de62a60b6c25ff66860b5ed7105cf65560b6996096ae5f458d60561c6266455f863961861b) 0x74e00060b6885fa4c05a060b63a6af59560b71e67365858b60b6645d86685dd61d63061362c5ff5f7607626612)) (cond (Nat.ble 16 w) (cond (Nat.ble 18 w) (cond (Nat.ble 19 w) 0x66176b60b6346ee5558a560b53675669d60b60955663354360b5ef5ac5b465d5ac60a6a56216075e15df605616 0x33060b60b2943e560b60b60b60b54977860b65b60b60b77c60b6455d36c660b60b61162e63461f62460b61a606) (cond (Nat.ble 17 w) 0x60c5c960b69b5795a641c60b6bf6b06b360b57f65f6ac6c860b6375ee6016335e564d61461b5ee5e65e85ff61a 0x7327e05e24966bc6556275d066c5946825ef6205d56575b066e5d36456215415cb62762a61d61b5f55f560a60f)) (cond (Nat.ble 14 w) (cond (Nat.ble 15 w) 0x7327e06344966bc65562764666c5946826276205d56575b05a85d36456215415cb62762a61d61b5f55f560a60f 0x65e60b60bbcb85e60b60b60b60b86864360b62c60b60b69c60b55e6946e560b60b5fc57d65f5d95e660b5e2614) 0xae58aa53a6024bb60c4a86816f866164f5e767c50e5176905fe5a45896235e75e760561561d60d617638607612))) (cond (Nat.ble 6 w) (cond (Nat.ble 9 w) (cond (Nat.ble 11 w) (cond (Nat.ble 12 w) 0x31ba18a9e6d47474dd53f8818435a86086016af5ae6656534df5c16006086386055e564161360a6255f45f8613 0x39343144e50b5e66303c592b65a59456b5e763661a56161b67d61e5995e16396085d96045e96186075cf60f612) (cond (Nat.ble 10 w) 0x7be60b60b50f6a460b60b4fd60b49d6fa92557360b60b56f5f161e5c85ea60b60b69c5d85d561660760b624615 0x46f6bf64f6886175405c35a660156669f57760b6526e25e65df6085e062960a60f64e64e630603628608612603)) (cond (Nat.ble 7 w) (cond (Nat.ble 8 w) 0x8013e46383507d66a76844eb79869860d6a66296196116a556f6616a35d96425cd5cb61960e606619605615604 0x62260b60b64351e60b60b4f060b5a965a56860560b60b5a667c60360a63060b60b5a06115db62460060b5fb604) 0xae58aa6dc6024bb60c4a85956f866164f62f67c50e5176906185a45896235e75e760561561d60d617638607612)) (cond (Nat.ble 3 w) (cond (Nat.ble 4 w) (cond (Nat.ble 5 w) 0x31ba181786d47474dd53f3958435a86086156af5ae6656537375c16006086386055e564161360a6255f45f8613 0x3934317c850b5e66303c52eb65a59456b62f63661a56161b59961e5995e16396085d96045e96186075cf60f612) 0x7be60b60b50f6a460b60b71960b49d6fa2f157360b60b56f62561e5c85ea60b60b69c5d85d561660760b624615) (cond (Nat.ble 1 w) (cond (Nat.ble 2 w) 0x6b83c860b4043c75ba4fa60b5436ec7c860b6cb76964350f60b63067d6105d659a5bb59c6475f16465f860b605 0x59674460b6ba7f668e5ff60b70142a63460b66e5a47886a060b5fe63d5b16256cc6535ee5ec5db6185fa5f45ff) 0x67960b60b66053560b60b60b60b74357560b61660b60b5a060b61d5f765660b60b5cd61f5ed61e60560b61a605))))))
private lemma b4_3_sym : isSymLoopless 4 16777224 = true := by decide +kernel
private lemma b4_3_aut : autListOk 4 16777224 b4_3Auts = true := by decide +kernel
private lemma b4_3_eval {g : Nat} (hsym : isSymLoopless 8 g = true) {sc : Int} (hev : evalS4C 16777224 (fpSubC 16777224 [0, 1, 2, 3]) b4_3Auts b4_3Fk b4_3Col 4096 30 (-1547 : Int) g = some sc) :
 (∑ k : Fin 30, ∑ π : Equiv.Perm (Fin 8), F_sos8 (s := 4) (d := 2) rfl (graphOfNat 4 16777224) (fun G S => decCol 4096 (-1547 : Int) b4_3Col k.val (b4_3Fk (fk4N G (Fin.castLEEmb (by decide)) S))) ((graphOfNat 8 g).comap π)) = sc :=
 sos8_s4_eval_eq 16777224 4096 30 (-1547 : Int) (by decide) b4_3_sym b4_3Auts b4_3_aut b4_3Fk b4_3Col hsym hev
private def b4_4Auts : List Nat := [1672,83]
private def b4_4Fk (i : Nat) : Nat := tb 0xe79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e74e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e73e79e79e79e79e79e78e79e72e79e6ce79e79e79e77e79e71e79e6be79e79e79e76e79e70e6ee6ae67e79e79e75e79e6fe6de69a26964e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e63e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e62e79e61e79e79e79e79e79e79e79e79e79e79e79e79e79e60e79e5ae54e79e79e79e79e79e79e79e79e79e79e79e79e5fe79e59e53e52e79e79e79e5ee79e58e51e4d279e79e79e5de79e57e50e4c207e79e79e5ce79e56e4fe4b1840b9e79e5be79e55e4ee4a143040 6 64 i
private def b4_4Col (w : Nat) : Nat := evalNat w fun w => (cond (Nat.ble 29 w) (cond (Nat.ble 43 w) (cond (Nat.ble 50 w) (cond (Nat.ble 54 w) (cond (Nat.ble 56 w) (cond (Nat.ble 57 w) 0xc3061830c1860c3061830c1860c3061830c1860c3061830c1860c3061830c1860c3061830c1860c3061830c1860c3061830c1860c3061830c1860c3061830c1860c30 0xc30091c3c1860c306b5b0c1572bfb6b7b0c1860c3054d30c15c8c3055e30c1860be95a82e11a42c30586b029860c305ceb049860c2261830cd8aec3060fb0ed876c1a) (cond (Nat.ble 55 w) 0xaa45dc1a754d2cf16b93179d30d725fb3329876c656732d09718d2c678ad95886ba25f0af9d866c60673334d908be85f430e1760c5c615b13d880c2d618b0d5864c0e 0x14e06f3a51a2b8cfd86db071730c04696ad4d9ccbad607aecd5d6bbe662ad45a40c0160133d1848d425f8b2f98c8c2b640ae958c6c39603b03d848c2b61430a5864c3a)) (cond (Nat.ble 52 w) (cond (Nat.ble 53 w) 0x992890b72d900c485f82f5db7eb0e6402a79fd4d44604a609b38ce8600b50182ab686383399912c0f600b29987ac0d5e530e98cec0c6173131848c02612307d852c2b 0x2bc94a30f98c2dc672b2a2dd06a3175330b12c0c925f532f9a08ca767a33a176ec8961a2ea1950c616382eb5a6cbd860ab1d5904c4961bb12d87abfd61230a1846c33) (cond (Nat.ble 51 w) 0xb625de2d3966ebea57c273d7a08305c8a701b48d805202ee58cab385ed2d2d4ecbbb60b2e9970ecc65f93191824ca060b307d922bf5625b0b9886c356023089868c3f 0x3806f3a518e08b6386db111730c04696b4356f4cb3607b2b55d6ca2662b43d680c0160133d1848b1e5f8b2f97f8c35640ae957fac3962cb03d848c3561430a5864c3a))) (cond (Nat.ble 46 w) (cond (Nat.ble 48 w) (cond (Nat.ble 49 w) 0x125a6a6313219ec675544294d12b7165b278d6f68a95683235b4cb2c5fb34f96d8beb5c6b009954b5863b32a58c2c49638afd98b8c8c615b1318e0c1462530e584ec31 0xc30785d4b1860c30718b0c1692a0364eb0c1860c30812b0c1594c3055db0c1860c1b5832f696d2c306923119860c3063b2fe5860c016183105886c30611b0c5868c27) (cond (Nat.ble 47 w) 0x161247d36ed5f8d397612a8189accc576b8b95e2d9e51dafbd9a8c7c622b519b7ac6161a3495840bd164731357f8c44643b2618cec0d642b0698a4c116023115866c28 0x15a494a30f97fea9a72b3755d06a3175330d1e00bce5f52e89a08bb967a2de1952c8961a2ea1950bff6382eb5654c8860ab1d57bcc49614b12d87ac6361230a1846c33)) (cond (Nat.ble 44 w) (cond (Nat.ble 45 w) 0xc30396b8dd860c306f0b0c1340df05fab0c1860c3050430c179ec306acb0c1860d406c12ecdb08c30686ae85860c30623af25860be56183059878c30619b03185ac2b 0xdbc5dc1a75beeb6f6b93009d30d725fb2e5984abfb6733479718b34678b3ed83aba25f0af9d866c00673334d7b8c785f430e1960c5c61ab13d880c33618b0d5864c0e) 0xc30b7e2779860c30896b0c1162b0132430c1860c3057bb0c195ac3060630c1860cbe619ae31930c305d9af29860c30624b161860c256182ff1840c3061e310184ec1c))) (cond (Nat.ble 36 w) (cond (Nat.ble 39 w) (cond (Nat.ble 41 w) (cond (Nat.ble 42 w) 0x6066a63130f22bf95541eecd12b7165b39f59cafb75682f4db4cd345fb2c899e8beb5c6b009954d0863b32a57fec17638afd9808c8c61ab1318e0c4c62530e584ec31 0xd985e8af3e01eaa6559bc45e88cad68bac0936cf194d63061b00abe5a12fb58b2b9c6012e7973cd0a652afb180cbc4615b08982cc476122fad85cc1262b3061876c2b) (cond (Nat.ble 40 w) 0xece890b72d7c0c185f83225b7eb0e64037090ecb1c604bb79b38b78600ac81896b686383399912c51600b299846c535e530e97f2c0c6193131848c5e612307d852c2b 0xcfe5de2d39a52c7657c3a457a08305c8ba81578ae0520329d8cad285ed3455bd4bbb60b2e9970eb9a5f9319189cbc060b307d79ebf560ab0b9886c2b6023089868c3f)) (cond (Nat.ble 37 w) (cond (Nat.ble 38 w) 0xac85e8af3d0a2dba559a53de88cad68bb579d549474d63121b00da25a131cd80eb9c6012e7973cb56652afb18b4c9c615b089894c4761e2fad85cc4e62b3061876c2b 0x24e47d36edac8b27761370189accc576a8c9adeac251db1c59a8be4622ac69546c6161a3495840c8f64731358c8c1c643b2617f2c0d5edb0698a4c4f6023115866c28) 0xc3052e2749860c3060930c1472c6875030c1860c306d230c1dd4c304b230c1860b3166c33f9870c30610afb1860c3065eaf65860c2a61830bd824c3060eb08182ac20)) (cond (Nat.ble 32 w) (cond (Nat.ble 34 w) (cond (Nat.ble 35 w) 0xdf54362b321d6c8d7d0aa29450bc356eaaed5f2ec36f72c218a4bba549aa597a6cbb643b1a5794b1a65e2f29908c6b605b12d7aac5262eb0a587ac2961eb08d868c37 0x9054c934fd0d50c55a9b645e56d634cd2bf961eb3267aae41c52b226942f9d974ba8643b0fd780c575f5af21a1acaf62e2f99848c0262c314187ac4b626b12985ac31) (cond (Nat.ble 33 w) 0xaf684b312995098049f3f1550afff5f5b75dd34b2e537b6fd584b5f5a2a7919fab97622b36d836c2463bae2196ac1a5f8afa5870c30629318d842c1561030d987cc31 0x12f8660bbc4cf695446539b174acf25733759aa2db65e535ad6d2bf052a316d4b6ca9618af2d80abfa64ab31996abe26223225886c48619b089818c2d61730c9850c31)) (cond (Nat.ble 30 w) (cond (Nat.ble 31 w) 0xa4d6c9b0f60a072959c9da5a8ebc073da589a0cba162f3b1d714d815deb2218f8ba36f8304992cbfa5fab07d8b2c1e64cb1b57d6c7661eb031852c2e6143131886c2d 0xc306760ae5860c305e830c1f10dbe6a630c1860c30693b0c1812c305a930c1860c0a4dcaefd9f8c30644ae59860c3064fb141860bef61830918b4c30610b10987ec4c) 0x90e6e43f1d0a10b4429b51da48c6d54a28c96f2ad26c1b6d1b18c406602fe9822d3358c329d9e4c9560530f56cac1a618b0297e4c82620304982ac0d60e3091888c33)))) (cond (Nat.ble 14 w) (cond (Nat.ble 21 w) (cond (Nat.ble 25 w) (cond (Nat.ble 27 w) (cond (Nat.ble 28 w) 0xcb865f4515490bda6bd2b9d386abb73928918b2ba16883359880d206622cd1a5ac265fa32198a2c4d614b011878bd9608b1a997abf063b30c184ac4563230f587ec31 0xd346a1b3e586ec0967aba0930cf6f6a2aac9932f395ce3a3d8b2b916f137dd930c9e63cad096f8c7a61c32518e8c6e61e30b584ac3e61c3101832c5a614b0d9860c41) (cond (Nat.ble 26 w) 0x114b351aefa25b1846c5aded9d0c9166434b56c6bc15feb269a8cd985cbae79510c545c52e9d848c4a5ddb1c1830bbb612b09589ac4d62a30c57fac5a617b11584ac32 0x18605d2aad8f56d785d02495ca8b4c666aa7d912b39682303d962d015d131b180cdde6862ea98fccbf643b20d9b2c4060faecd798bf861030bd848c17612b0f586cc29)) (cond (Nat.ble 23 w) (cond (Nat.ble 24 w) 0xba865f4515c30c866bd35e5386abb73938f180ecbf6882e29880b4066234b1666c265fa32198a2c13614b011848c87608b1a9746bf05f530c184ac1b63230f587ec31 0xe704eb2edcf60bf455d1991c3ae3164aaed1664bde60832d56c29355fc2e61894cfd624340190ab99616320d7dcbd660731b98a6c1c600b08d892c2e62430ad81cc40) (cond (Nat.ble 22 w) 0xc302b312a1860c303eeb0c0cd4a015f630c1860c3071930c195ec3076830c1860b0b617327188ec30655b0c9860c305f5b1dd860c106182fc180ec30614b099876c2c 0xbaa6d1167da9150163e32356e6a9d5d22ef5e6ee25635377d68cbe25713011952ce763f3191822ba05c4b06d856c025fcb0a584ec50609b0f9866c1e62630b986ec34))) (cond (Nat.ble 17 w) (cond (Nat.ble 19 w) (cond (Nat.ble 20 w) 0xc3075531c1860c304be30c1ab2d83686b0c1860c30614b0c18d2c30647b0c1860d8462bb28d6c0c305ad3351860c30643311d860c01618308d91cc30624305589cc1c 0xaf248138e9844be484cb361aa2e265f92ac5af4b49674a9e9912a9964fb4ed954c1c617b0857f2c225e9af9d8e0b6761eb14d7eac9862d311986ac6060fb04186ec31) (cond (Nat.ble 18 w) 0xd595312e556b0cab62eb3499e6b685c0ad0964ccfc578afb564ed8c61bae91a02bfc5ceb01993eba3608b171934c2666f3179900bfd5dfb1c17e8c4f626305986ac27 0x568660bbc63caf0c46527d174acf25732a2961eaaa5e52bd56d2c7052a3015c0aca9618af2d80ac6664ab319756c7e622322583ac48616b089818c3361730c9850c31)) (cond (Nat.ble 15 w) (cond (Nat.ble 16 w) 0xd6e48138e987cc7c84cae21aa2e265f936bd5ccd17674b799912dc764fac9576cc1c617b0857f2c3e5e9af9d7e0cf961eb14d8d6c98603311986ac0060fb04186ec31 0x715351aef8e666dc6c5b3959d0c916642ccd9fac9f5feaf19a8cac85cbb309bb0c545c52e9d848c165ddb1c1890ca5612b095826c4d60630c57fac06617b11584ac32) 0xc3065ac479860c3060eb0c1f26bc648d30c1860c306e1b0c13e0c3063030c18609e1669ae319f8c30614b259860c3061e2fa1860c486182fd18b0c30621b0a184ac42))) (cond (Nat.ble 7 w) (cond (Nat.ble 10 w) (cond (Nat.ble 12 w) (cond (Nat.ble 13 w) 0xf526e43f1e0207ac429ac65a48c6d54a38b99ced8e6c1aab1b18c20660319989ed3358c329d9e4bcb60530f59f6c46618b0298dcc82610304982ac5360e3091888c33 0xc308043931860c3089d30c1a2ce286e5b0c1860c3052330c18c2c305ff30c1860c1356633417e6c30629b191860c305eab001860c186182f5580ac30622b10185ec28) (cond (Nat.ble 11 w) 0x9f04eb2ede160c6c55d47f1c3ae3164ab2b1a5cc826082ead6c2f2b5fc332182ccfd624340190acc7616320d8e4c8a60731b981ac1c62fb08d892c3262430ad81cc40 0xe4175caeacda8a594c0c3b5464e9b69fa3895fed336ecaea56e0db46472d55874c385e02e957d6bc75c8aef1790c0762a30d186ac0c61bb015878c2d60fb09982ec1c)) (cond (Nat.ble 8 w) (cond (Nat.ble 9 w) 0xa6b4362b30eeabd37d0b759450bc356eb695ace99d6f735618a4ca6549b72991acbb643b1a5794d4665e2f297b8bf5605b12d916c52601b0a587ac3761eb08d868c37 0xe136c9b0f502113759cc3dda8ebc073dbbf96b4cbf62f2665714adf5deaf617c8ba36f8304992cc665fab07d80ec4264cb1b58eac76611b031852c326143131886c2d) 0xb075312e55a10bb562eae399e6b685c0b479a74b64578b1cd64ead461bb2f16bebfc5ceb01993ecbd608b17178cc3a66f31797c0bfd650b1c17e8c11626305986ac27)) (cond (Nat.ble 3 w) (cond (Nat.ble 5 w) (cond (Nat.ble 6 w) 0xf5b4c934fdfec79b5a9ab3de56d634cd3589aa2d2e67ab341c52d3e69431e574cba8643b0fd780c095f5af216a6bb162e2f99878c02604314187ac15626b12985ac31 0xb2c6a1b3e5852c5767aa77930cf6f6a2b6b978e9275ce27458b2ccf6f129a5790c9e63cad096f8be661c32517d8bf261e30b5876c3e6143101832c06614b0d9860c41) (cond (Nat.ble 4 w) 0x5d2aada16aae85d03cedca8b4c666b7057aed276823145962b5f5d12fd18b4dde6862ea98fcba1643b20d70ec2060faecd928bf862030bd848c49612b0f586cc29 0xa1f75caeae318e074c09dcd464e9b69fbdf9ac2b2d6ecb2dd6e0aac647342d84cc385e02e957d6c995c8aef1930c5962a30d1856c0c614b015878c3360fb09982ec1c)) (cond (Nat.ble 1 w) (cond (Nat.ble 2 w) 0xd6a84b3129770ee049f226d50afff5f5aa2538cd32537aa85584d015a2b9f16c6b97622b36d836c3c63bae21756c465f8afa5850c30607318d842c4b61030d987cc31 0xcb66d1167d63035f63e2f4d6e6a9d5d2328d252a3b6352a0568cc7e571317176ece763f3191822cc05c4b06d86ac5e5fcb0a5872c50626b0f9866c4262630b986ec34) 0xc30475b72d860c3047e30c1d6468864eb0c1860c3051c30c13c6c30702b0c1860d205cab3e16d4c30637ad79860c30632af81860ca361830b584cc3061a30fd82cc22)))))
private lemma b4_4_sym : isSymLoopless 4 50399244 = true := by decide +kernel
private lemma b4_4_aut : autListOk 4 50399244 b4_4Auts = true := by decide +kernel
private lemma b4_4_eval {g : Nat} (hsym : isSymLoopless 8 g = true) {sc : Int} (hev : evalS4C 50399244 (fpSubC 50399244 [0, 1, 2, 3]) b4_4Auts b4_4Fk b4_4Col 8192 41 (-3120 : Int) g = some sc) :
 (∑ k : Fin 41, ∑ π : Equiv.Perm (Fin 8), F_sos8 (s := 4) (d := 2) rfl (graphOfNat 4 50399244) (fun G S => decCol 8192 (-3120 : Int) b4_4Col k.val (b4_4Fk (fk4N G (Fin.castLEEmb (by decide)) S))) ((graphOfNat 8 g).comap π)) = sc :=
 sos8_s4_eval_eq 50399244 8192 41 (-3120 : Int) (by decide) b4_4_sym b4_4Auts b4_4_aut b4_4Fk b4_4Col hsym hev
private def b4_5Auts : List Nat := [1672,1665]
private def b4_5Fk (i : Nat) : Nat := tb 0xa3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468cca3468d1a3468d1a3468d1a3468cba3468d1a3468d1a3468d1a3468caa3468d1a3468d1a3468d1a3468c9a3468d1a3468d1a3468d0a3468c8a3468c0a3468d1a3468cfa3468c7a3460bfa3468d1a3468cea3468c6a30e8bda2ea8d1a3468cda3468c58909f3c76e5c37a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468b6a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468b5a3468b4a3468d1a3468d1a3468b3a3468ab47468d1a3468d1a3468b2a3468aa44868d1a3468d1a3468b1a3468a94078e51a3468d1a3468b0a3468a83e74d9aa3468d1a3468afa3468a7325c88f13468d1a3468aea3468a6305880e101e8d1a3468ada3468a52a4c68b0c10151a3468aca3468a4284860a0a0c080 7 128 i
private def b4_5Col (w : Nat) : Nat := evalNat w fun w => (cond (Nat.ble 41 w) (cond (Nat.ble 61 w) (cond (Nat.ble 71 w) (cond (Nat.ble 76 w) (cond (Nat.ble 79 w) (cond (Nat.ble 80 w) (cond (Nat.ble 81 w) 0x2f29794bca5e52f29794bca5e52f29794bca5e52f29794bca5e52f29794bca5e52f29794bca5e52f29794bca 0x88c6f379ea5ed89ebca64b3291588ccc5c5ae5972cbab5edadb17a2b355dd2c257deba45f0af357acbd2) 0x45f1a12b305d1b18d3e2d6d5a030d1900ba65b82d8972eba25dd30fd8bac305b62c217a6bf75d1aec5796bc9) (cond (Nat.ble 77 w) (cond (Nat.ble 78 w) 0x45f1a12b305d1b18d3e2a275a030d1900ba65b82d8972eba25dd30fd8bac305b62c217a6bf75d1aec5796bc9 0x2b9d842fd348aae318dabca391af7931cbfe5a4ac457fcb4a67e2fb57b8be35bbaff97c6bea6002e01778bcd) 0x640d7e6aa68db1af9604bca56d2f756cab845863015808b5b6002939840b6e600ae01710b835e72ec9774bcd)) (cond (Nat.ble 73 w) (cond (Nat.ble 74 w) (cond (Nat.ble 75 w) 0x2ba94b92157f2b00d716d465b83111954c1c601abb98eebad5da2b4d74abd95d9aee57a4c0e5ef2f697b0bce 0x2ba94b92157f2b00d716a4e5b83111954c1c601abb98eebad5da2b4d74abd95d9aee57a4c0e5ef2f697b0bce) 0x277daa2c254c5b961808bca4c4aea9844b8662db139886ca66722acd74cc3c5c8aff575abe25d42e6d7cabbf) (cond (Nat.ble 72 w) 0x524919cedf356a57d3b2bca580a6b58a8b6b632bb0587cb6a63cb29987ebe9629ae217d4be95f5afc979ebc9 0x11ede1ca9073eac2d76470153aaf0d7d0bfc4912e3584cb7c627b2c592cbff617af397c2bd65d82fa5792bc7))) (cond (Nat.ble 66 w) (cond (Nat.ble 68 w) (cond (Nat.ble 69 w) (cond (Nat.ble 70 w) 0x11ede1ca9073eac2d76509353aaf0d7d0bfc4912e3584cb7c627b2c592cbff617af397c2bd65d82fa5792bc7 0x2bdd0ca89e517b71dd40bca5982d51602da360c2ce16d2bed5d92f45750ced5ad2c05750b9a5d9afa977ebcf) 0x2422a10e9249a2a155fabca662ade5802d6d5eeafb56eac9654aaeb59ccbe85e9b09576ebe85d82f0d7b8bde) (cond (Nat.ble 67 w) 0x28b9198d4762934ad8a4a51663ad4d698c595f1af3d704c545f22f3d7d4c2862a30f5812bbf5f42ea9764bc3 0x24c59bc598615a6dd7e0a7f4cf2d0181cb7372ead1167ebea5e8ae4d93ab6d5df2f257debea5f62f5d7a0bce)) (cond (Nat.ble 63 w) (cond (Nat.ble 64 w) (cond (Nat.ble 65 w) 0x28b9198d4762934ad8a4d43663ad4d698c595f1af3d704c545f22f3d7d4c2862a30f5812bbf5f42ea9764bc3 0x2445630ce26b3b2c5908bca6422785acccd35daae9d5cabb36402f45906b415c3b0bd7c4c495faafa17b0bbd) 0x3369666d05715aa5930eb40575ad998a8d265c4aec1770c535e32ecd7bcc315b42ed1710b995dd2f51784bce) (cond (Nat.ble 62 w) 0x24c59bc598615a6dd7e0d154cf2d0181cb7372ead1167ebea5e8ae4d93ab6d5df2f257debea5f62f5d7a0bce 0x3369666d05715aa5930ec54575ad998a8d265c4aec1770c535e32ecd7bcc315b42ed1710b995dd2f51784bce)))) (cond (Nat.ble 51 w) (cond (Nat.ble 56 w) (cond (Nat.ble 58 w) (cond (Nat.ble 59 w) (cond (Nat.ble 60 w) 0x2e4d59eb08424c6255babca6491f0526ab5756b2edd9f0b6f5c22bb9926b5e5aeaf55766bc35f42f6d78abce 0x25e60c0c9f6432a5d42ebca628333d498a316163079918b6a5f52e0560cc325e3afb17a8c205f02f917c2bc2) 0x2f5a366cde714b4bdb54bca525adc592cdd6665b669702bff5b02d5d69eb6e5c22f4191cb645d5afc1766bc8) (cond (Nat.ble 57 w) 0x44f582a9cd58a3649a16cca6883731a1cbad5f62c899e8c995fc2fad884b5f606af51810bdf5e5af0d79abcd 0x44f582a9cd58a3649a16aca6883731a1cbad5f62c899e8c995fc2fad884b5f606af51810bdf5e5af0d79abcd)) (cond (Nat.ble 53 w) (cond (Nat.ble 54 w) (cond (Nat.ble 55 w) 0x2b55e80bba50c2cc93f2bca82cb46d54abbb52e309963ec26611ab3991abd15be2d6d7e8bbe6062f61770bc9 0x24fde42999574a82d8dabca5b82b055aabe35a02fad7d8bdc54a31854d8c0861cad3172cc2a5fa2f2178cbc5) 0x3395c68d326f73195d8ebca6ee383d71a98964e2f29ae8bee60bb2916b2b8b5bcaee57ccbc75f3af8578ebd2) (cond (Nat.ble 52 w) 0x2c3963aa1d487b1d541abca70d2d19ad2b0d5c52c71770acb616b12575abf75c3b0017fcba85d5ae89790bda 0x2a95894c3f5883d811e4bca754ab6d83eb1569d2cd96acbc7608ae7d826c465dd303577abe55c3afed762bc4))) (cond (Nat.ble 46 w) (cond (Nat.ble 48 w) (cond (Nat.ble 49 w) (cond (Nat.ble 50 w) 0x402d7709626fb2b4982c8ea671adc16facfe5bdad6159cb6d5ffaf6d694bba5f5b255740c135e2af39796bd3 0x402d7709626fb2b4982ceaa671adc16facfe5bdad6159cb6d5ffaf6d694bba5f5b255740c135e2af39796bd3) 0x3a0de16cb07292f7d612bca543a4f973ca396822e557c4cb3576afb98b2b816242e25736bd25f8af0176cbce) (cond (Nat.ble 47 w) 0x33a5800eab5e1301d882bca56834656cabee595b139552c475d33001816b055c9ae4d842be75cd2f7d7a0bce 0x278d77aba75debe7565cefb5e4b201670a0d602aec1728b5c5f52b457a6c1b6012e997debb25e3af6d78cbd0)) (cond (Nat.ble 43 w) (cond (Nat.ble 44 w) (cond (Nat.ble 45 w) 0x278d77aba75debe7565c8995e4b201670a0d602aec1728b5c5f52b457a6c1b6012e997debb25e3af6d78cbd0 0x44fd0c49fe7842b25796bca63cae95562cef5ce35e98d0bfc6232ef57faba15c9312d6d0ba15dd2f057b6bd6) 0x2234f5d05b4b435256b0bca567ad2d686c32531ad95756bb562dafbd68ca7060e2db97bebd05e9af61776bdd) (cond (Nat.ble 42 w) 0x1e99ca4a9351532b5592d0a604b0859dcd0b65fb171958c6c60330215feb3e5e1ad9d712bdd5e92f0577cbc9 0x1e99ca4a9351532b5592a8a604b0859dcd0b65fb171958c6c60330215feb3e5e1ad9d712bdd5e92f0577cbc9))))) (cond (Nat.ble 20 w) (cond (Nat.ble 30 w) (cond (Nat.ble 35 w) (cond (Nat.ble 38 w) (cond (Nat.ble 39 w) (cond (Nat.ble 40 w) 0x1c05254da35b92ce569abca4afb6f9472d0a6d1acd5b2ca1d543b1798d4bd45dcb10d6dcbde5d52f2d76abd0 0x1c21726ae564eac695cebca53eb0fd860b225c9b5297cabac5faaf79708bf16112fc582eba15c7aedd786be1) 0x34d981882e4261ffda4065d5daa9bd558a9c5852dc172eb9e5e8ade166cba65b82f1d7dcbea5db2f3d798bca) (cond (Nat.ble 36 w) (cond (Nat.ble 37 w) 0x34d981882e4261ffda411375daa9bd558a9c5852dc172eb9e5e8ade166cba65b82f1d7dcbea5db2f3d798bca 0x33d983cd54693b559c66bca4e736d5314c485b332d160cd5b5ce2e8173cbf45cb2f31734bf55ee2f51794bb8) 0x2ae9c6eb2d5962cad9c2bca6582b115acd6866cb0b18a6b5d658b1717c2bc55c2b06d7eab7f5d6af457c2bc2)) (cond (Nat.ble 32 w) (cond (Nat.ble 33 w) (cond (Nat.ble 34 w) 0x227136cb05548acd1632b8557a316989ea3d5ec320161cc405adaedd7d6c105e92f95734ba85f32f4d7c4bd4 0x2e618deba06aa2b1d6daa475e52e41686b565e92ffd7f6c0662eb095796bd75e02e4571abc45d5af397a6bc7) 0x227136cb05548acd1632c0f57a316989ea3d5ec320161cc405adaedd7d6c105e92f95734ba85f32f4d7c4bd4) (cond (Nat.ble 31 w) 0x45ed4d8c3a727b30137ebca6352bdd66eb185ba2e457aebaf5933261708bea5bbaf917a0bf85e7afe9772bcf 0x357dd20bfc5de3ab1bf0bca6b3adb57aebac5b92e11830c4061231357e0c205e0ada56d2bc35e12eb97b4bd9))) (cond (Nat.ble 25 w) (cond (Nat.ble 27 w) (cond (Nat.ble 28 w) (cond (Nat.ble 29 w) 0x32edb92e9f6383511b32dd9614b19d6b8b7a606302d4a6b135df31757c0bcf636aebd7aebab5fc2ecd7a6bd1 0x2e618deba06aa2b1d6dad4d5e52e41686b565e92ffd7f6c0662eb095796bd75e02e4571abc45d5af397a6bc7) 0x32edb92e9f6383511b329bb614b19d6b8b7a606302d4a6b135df31757c0bcf636aebd7aebab5fc2ecd7a6bd1) (cond (Nat.ble 26 w) 0x328197aab35e131f99dabca5d22c9d7e6be1595ade170ec995aeb0256d2c2c636af656cebb06062fa5780bd2 0x350cd9c9a26dcbb21150bca64b2e8991cb5e524ad197ecc28559301565ab8f613af95828ba15d82f017e2bbf)) (cond (Nat.ble 22 w) (cond (Nat.ble 23 w) (cond (Nat.ble 24 w) 0x3d812b6b7e5a5b80d40cd7961b30dd560cfc67d2f69658b435e0b0096a8bb35efaed97d2bd55d5af557a6bc9 0x3745a56b1a53c39056d8b8a51c2d358bad8255aae056ecb6a5c82de97d2b596122dd9752be25dd2f117a2bc4) 0x24b0fd4d7659bb591930eb9698ae997c6b3d63cb1dd6dcbc15c82f7d882b345f22ec166abd45d62efd79cbc6) (cond (Nat.ble 21 w) 0x3d812b6b7e5a5b80d40ca1b61b30dd560cfc67d2f69658b435e0b0096a8bb35efaed97d2bd55d5af557a6bc9 0x40d92f6bb64df20cd546bca55fb44d5e4a6960dac4981cbff5852fc1878b7064faf15826bc95c72f11780bb7)))) (cond (Nat.ble 10 w) (cond (Nat.ble 15 w) (cond (Nat.ble 17 w) (cond (Nat.ble 18 w) (cond (Nat.ble 19 w) 0x27a9548f4961429c54a0a825b62fd5824be666eaf35616b2e5e1af41790c2e5e32d717debd95e62f157a4bc7 0x22f1bc6a8f6f534a962cd695f3b015914a8556b3541744abd5742f117bcb7f5872ff176abcc5e92ea9782bc0) 0x3745a56b1a53c39056d8c0a51c2d358bad8255aae056ecb6a5c82de97d2b596122dd9752be25dd2f117a2bc4) (cond (Nat.ble 16 w) 0x27a9548f4961429c54a0d125b62fd5824be666eaf35616b2e5e1af41790c2e5e32d717debd95e62f157a4bc7 0x2ad5ea6c2974e347d6f0bca655a78d300b9066da9a1642cba5af322d760b695c32f717deb605d7ae657a8bc2)) (cond (Nat.ble 12 w) (cond (Nat.ble 13 w) (cond (Nat.ble 14 w) 0x3a71244928613b5b9cbab905ffb3d16b4c8a5dab009844b555d9b1398ccc0a5ccaee579cba86052f597a0bc0 0x24b0fd4d7659bb5919308db698ae997c6b3d63cb1dd6dcbc15c82f7d882b345f22ec166abd45d62efd79cbc6) 0x22f1bc6a8f6f534a962ca2b5f3b015914a8556b3541744abd5742f117bcb7f5872ff176abcc5e92ea9782bc0) (cond (Nat.ble 11 w) 0x3a71244928613b5b9cbac045ffb3d16b4c8a5dab009844b555d9b1398ccc0a5ccaee579cba86052f597a0bc0 0x2f3a0acdb840a9b3942ebca82fb76d702dbb605accd6d0ac15dfae0179ab835d6ae79726b995fc2f0d796bc2))) (cond (Nat.ble 5 w) (cond (Nat.ble 7 w) (cond (Nat.ble 8 w) (cond (Nat.ble 9 w) 0x276912e7e84faad8de0ebca6b9b1099bcd7e5b633e9878bc657bab457f6c7e6352f5580ac3c5d72e7d77cbce 0x1d2d35ac3c55d24dd3d6aec64532f97b8b2f5d7aed56acc8762aaf5d7e6bc76092ff970ebb25d72f45772bc0) 0x30d5ede9f64f1b5b92dea0c51e31b178ec495d3ae1d89cb2e5e92d0173abcc646300d732b725ee2f857b0bc5) (cond (Nat.ble 6 w) 0x1d2d35ac3c55d24dd3d6ca864532f97b8b2f5d7aed56acc8762aaf5d7e6bc76092ff970ebb25d72f45772bc0 0x3b8d784bee438337207ebca48b3385f2ca9a5c1aac9500b3b5f12f196ccb9859eb0856d0b8b5e62f91772bc5)) (cond (Nat.ble 2 w) (cond (Nat.ble 3 w) (cond (Nat.ble 4 w) 0x3140fc8afe4832f68904bca50ab39d98ecda590ae757ccce95ab318976cbe157bb0c5822bb961aaef1796bcf 0x29cd33103751920b9d9ce5564e26219e2be85bcad5d924bdc5912ea97b0bf15dc2f3d7d8b845e62f417aebc5) 0x30d5ede9f64f1b5b92ded8851e31b178ec495d3ae1d89cb2e5e92d0173abcc646300d732b725ee2f857b0bc5) (cond (Nat.ble 1 w) 0x29cd33103751920b9d9c93f64e26219e2be85bcad5d924bdc5912ea97b0bf15dc2f3d7d8b845e62f417aebc5 0x26857e893684eb13d382bca663a421c7abb066c2ec5870b0964aafe96d8bff623add5790bc16022ea9780bc2))))))
private lemma b4_5_sym : isSymLoopless 4 50333704 = true := by decide +kernel
private lemma b4_5_aut : autListOk 4 50333704 b4_5Auts = true := by decide +kernel
private lemma b4_5_eval {g : Nat} (hsym : isSymLoopless 8 g = true) {sc : Int} (hev : evalS4C 50333704 (fpSubC 50333704 [0, 1, 2, 3]) b4_5Auts b4_5Fk b4_5Col 8192 27 (-3018 : Int) g = some sc) :
 (∑ k : Fin 27, ∑ π : Equiv.Perm (Fin 8), F_sos8 (s := 4) (d := 2) rfl (graphOfNat 4 50333704) (fun G S => decCol 8192 (-3018 : Int) b4_5Col k.val (b4_5Fk (fk4N G (Fin.castLEEmb (by decide)) S))) ((graphOfNat 8 g).comap π)) = sc :=
 sos8_s4_eval_eq 50333704 8192 27 (-3018 : Int) (by decide) b4_5_sym b4_5Auts b4_5_aut b4_5Fk b4_5Col hsym hev
private def b4_6Auts : List Nat := [1672,1616,1665,1553,1602,1546]
private def b4_6Fk (i : Nat) : Nat := tb 0x870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c2870e1c3870e1c3870e1c3870e1c1870e1c3870e1c3870e1c3870e1c0870e1c3870e1c3870e1c3870e1bf870e1c3870e1c3870e1c3870e1be870e1b6870e1c3870e1c3870e1bd870dbb5870e1c3870e1c3870e1bc86e61b386c21c3870e1c3870e1bb74e1a3262bd72d870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1ac870e1c3870e1c3870e1c3870e1ab470e1c3870e1c3870e1c3870e1aa44861c3870e1c3870e1c3870e1a94078e43870e1c3870e1c3870e1a83e74d9a870e1c3870e1c3870e1a7325c88f130e1c3870e1c3870e1a6305880e101e1c3870e1c3870e1a52a4c68b0c10143870e1c3870e1a4284860a0a0c080 7 128 i
private def b4_6Col (w : Nat) : Nat := evalNat w fun w => (cond (Nat.ble 34 w) (cond (Nat.ble 51 w) (cond (Nat.ble 59 w) (cond (Nat.ble 63 w) (cond (Nat.ble 65 w) (cond (Nat.ble 66 w) (cond (Nat.ble 67 w) 0x53329994cca6653329994cca6653329994cca6653329994cca66 0x5332df54cca664522b314c4ae74cc2999488a4853b2b354d6a75) 0x728b1e5d00b9c6ada259792a694b62d69498a5f54129cd4bca6d) (cond (Nat.ble 64 w) 0x52ab1e592a79d6ada259792a694b6250d498a5f54129cd4bca6d 0x267a26172ea9052a27516428c34e8ac0d3e6a5954028c14b0a59)) (cond (Nat.ble 61 w) (cond (Nat.ble 62 w) 0x345b1e483abf96ada259792a694b62a55498a5f54129cd4bca6d 0x4c72261514a3752a27516428c34e8a3893e6a5954028c14b0a59) (cond (Nat.ble 60 w) 0x86aa261222a6b52a27516428c34e8ad353e6a5954028c14b0a59 0x5332ebd4cca662f5a5957beade466a99977e9ca564a8f94cca6d))) (cond (Nat.ble 55 w) (cond (Nat.ble 57 w) (cond (Nat.ble 58 w) 0x53328554cca666b329a1332aab583299962ca7e4c8a93557aa39 0x1b7d7be8e454baa7d636b3c5e5aa4961ca60521a90151ea76) (cond (Nat.ble 56 w) 0x6baa37146abde52d25dd5cea5154529c53f0a40500aae94f4a71 0x5df1b7d436da754baa7d636b3c5e5a92161ca60521a90151ea76)) (cond (Nat.ble 53 w) (cond (Nat.ble 54 w) 0x9b99b7d2728a754baa7d636b3c5e5a96161ca60521a90151ea76 0xb5beb578684d51e2929730acc529aab95aaaff51fa9914c8a57) (cond (Nat.ble 52 w) 0x4fca37150078352d25dd5cea5154529953f0a40500aae94f4a71 0x5ce3eb548aeb151e2929730acc529a8295aaaff51fa9914c8a57)))) (cond (Nat.ble 42 w) (cond (Nat.ble 46 w) (cond (Nat.ble 48 w) (cond (Nat.ble 49 w) (cond (Nat.ble 50 w) 0x64d1f05ca49b3597b0518b696d534a7854c6a8c542a95d4fea6c 0x3e223714f8bd152d25dd5cea5154529713f0a40500aae94f4a71) 0x915beb525483351e2929730acc529a9e55aaaff51fa9914c8a57) (cond (Nat.ble 47 w) 0x5361f05202b9e597b0518b696d534b1594c6a8c542a95d4fea6c 0x4169f04fbe9e0597b0518b696d534a3ed4c6a8c542a95d4fea6c)) (cond (Nat.ble 44 w) (cond (Nat.ble 45 w) 0x53337794cca6641c27655d4ac7552a99957ea5a551aa655b6a69 0x53328854cca664f4a8914faab7551a999468ae652fa9994faa60) (cond (Nat.ble 43 w) 0x53323f94cca666c1a6a509c9ae4c3a9993c2aab5362849500a65 0x61c2b056b0927686b13538abc252624c55d8a8254ca999478a5e))) (cond (Nat.ble 38 w) (cond (Nat.ble 40 w) (cond (Nat.ble 41 w) 0x5322b05620c71686b13538abc252630655d8a8254ca999478a5e 0x5c5af2e798a3158ea84d2128fd59d298955c9dd537aa814c8a68) (cond (Nat.ble 39 w) 0x44b2b0519499b686b13538abc252627a15d8a8254ca999478a5e 0x4e1af2ced0a2e58ea84d2128fd59d2c8955c9dd537aa814c8a68)) (cond (Nat.ble 36 w) (cond (Nat.ble 37 w) 0x4f22f2c7fcad458ea84d2128fd59d26b955c9dd537aa814c8a68 0x5332af14cca66535ab914a8a5b516a9996bea0f4f1a8c5406a85) (cond (Nat.ble 35 w) 0x53330d14cca665752cf15089ae5e129992f0ad2540a8e145ca8b 0x4ce3995506c9a3982851408a0556728e5550a4b524a8b14c6a5d))))) (cond (Nat.ble 17 w) (cond (Nat.ble 25 w) (cond (Nat.ble 29 w) (cond (Nat.ble 31 w) (cond (Nat.ble 32 w) (cond (Nat.ble 33 w) 0x68d9eed8c298f4c4a6ad3949d44c1a93545aacc4fe29354c2a69 0x530b99544a64d3982851408a055672b71550a4b524a8b14c6a5d) 0x4fe2969864a7e5c62bf9464a254dc2a113d6a56522a9fd4d8a58) (cond (Nat.ble 30 w) 0x40e1da5a56c40431aca138690d52da8d1698aff5522a3d4caa66 0x40a270165aa4347e2d29544b0f533298530ea41517a9354bea67)) (cond (Nat.ble 27 w) (cond (Nat.ble 28 w) 0x52f1eed74aba04c4a6ad3949d44c1aa2d45aacc4fe29354c2a69 0x5e227014bc82f47e2d29544b0f53329d130ea41517a9354bea67) (cond (Nat.ble 26 w) 0x3eda3551e6a864d72599402b2d56ba9c5474a4b55aa8b94c8a59 0x59ab995514c4b3982851408a055672875550a4b524a8b14c6a5d))) (cond (Nat.ble 21 w) (cond (Nat.ble 23 w) (cond (Nat.ble 24 w) 0x51729693c2a165c62bf9464a254dc28b13d6a56522a9fd4d8a58 0x4e29da5334669431aca138690d52dabe5698aff5522a3d4caa66) (cond (Nat.ble 22 w) 0x3a32701618d0d47e2d29544b0f5332aed30ea41517a9354bea67 0x584296923ca9e5c62bf9464a254dc2a093d6a56522a9fd4d8a58)) (cond (Nat.ble 19 w) (cond (Nat.ble 20 w) 0x533199d4cca66572281584ca625caa999588a10538abd1444a42 0x43237c91acc0f4e2b3654869e94cb2ad9454a49523aa3d4faa6a) (cond (Nat.ble 18 w) 0x7bd26a9a0c89642627414b0b1f573ae75308acf53faac5490a5c 0x6a89da50dac89431aca138690d52da811698aff5522a3d4caa66)))) (cond (Nat.ble 8 w) (cond (Nat.ble 12 w) (cond (Nat.ble 14 w) (cond (Nat.ble 15 w) (cond (Nat.ble 16 w) 0x52d37c92b27964e2b3654869e94cb2811454a49523aa3d4faa6a 0x63a37c9a04b8e4e2b3654869e94cb29e1454a49523aa3d4faa6a) 0xaa1e4d9baa274f4281d31cbbb46da94d588a7053e2a0d4f4a70) (cond (Nat.ble 13 w) 0x4cfa70148881947e2d29544b0f533290d30ea41517a9354bea67 0x51b26a98b4d5b42627414b0b1f573a219308acf53faac5490a5c)) (cond (Nat.ble 10 w) (cond (Nat.ble 11 w) 0x5d29e4d51cb1c4f4281d31cbbb46dab25588a7053e2a0d4f4a70 0x80f3555346b275c926693b4a6958a28e53c8aca54b29ad4f0a7c) (cond (Nat.ble 9 w) 0x3dc9eece58a034c4a6ad3949d44c1a96945aacc4fe29354c2a69 0x6bfa701382cd647e2d29544b0f5332a3930ea41517a9354bea67))) (cond (Nat.ble 4 w) (cond (Nat.ble 6 w) (cond (Nat.ble 7 w) 0x519235561ca614d72599402b2d56ba925474a4b55aa8b94c8a59 0x61427013909f647e2d29544b0f533280d30ea41517a9354bea67) (cond (Nat.ble 5 w) 0x2c0a6a8ba494142627414b0b1f573ac3d308acf53faac5490a5c 0x91c9e4cf8e9ef4f4281d31cbbb46da859588a7053e2a0d4f4a70)) (cond (Nat.ble 2 w) (cond (Nat.ble 3 w) 0x591b55542e8795c926693b4a6958a298d3c8aca54b29ad4f0a7c 0x692a355660a4b4d72599402b2d56ba9e1474a4b55aa8b94c8a59) (cond (Nat.ble 1 w) 0x1f8b5556f0b925c926693b4a6958a2a5d3c8aca54b29ad4f0a7c 0x533271d4cca6654eae5d44ea7c530a9991cca0e59f2921550a56))))))
private lemma b4_6_sym : isSymLoopless 4 117966856 = true := by decide +kernel
private lemma b4_6_aut : autListOk 4 117966856 b4_6Auts = true := by decide +kernel
private lemma b4_6_eval {g : Nat} (hsym : isSymLoopless 8 g = true) {sc : Int} (hev : evalS4C 117966856 (fpSubC 117966856 [0, 1, 2, 3]) b4_6Auts b4_6Fk b4_6Col 8192 16 (-2662 : Int) g = some sc) :
 (∑ k : Fin 16, ∑ π : Equiv.Perm (Fin 8), F_sos8 (s := 4) (d := 2) rfl (graphOfNat 4 117966856) (fun G S => decCol 8192 (-2662 : Int) b4_6Col k.val (b4_6Fk (fk4N G (Fin.castLEEmb (by decide)) S))) ((graphOfNat 8 g).comap π)) = sc :=
 sos8_s4_eval_eq 117966856 8192 16 (-2662 : Int) (by decide) b4_6_sym b4_6Auts b4_6_aut b4_6Fk b4_6Col hsym hev
private def r6Ids : List Nat := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34]
private def r6Gr (ri : Nat) : Nat := match ri with | 1 => 0x102002010804 | 2 => 0xc0322211814 | 3 => 0x1c2323231c1c | 4 => 0x20102012814 | 5 => 0x2010804 | 6 => 0x10002010824 | 7 => 0x10102010834 | 8 => 0x60102212814 | 9 => 0x60311180c | 10 => 0x1060311182c | 11 => 0x3060311382c | 12 => 0x162102212814 | 13 => 0x30002012824 | 14 => 0x30102012834 | 15 => 0x3030c0c | 16 => 0x142102210814 | 17 => 0x1c2123230c1c | 19 => 0x10003030c2c | 20 => 0x10103030c3c | 21 => 0x30003032c2c | 22 => 0x132003032c2c | 23 => 0x30103032c3c | 24 => 0x30303033c3c | 25 => 0x10000000020 | 26 => 0x112002010824 | 27 => 0x10701101038 | 28 => 0x1c2322211814 | 29 => 0x30100002030 | 30 => 0x70100202030 | 31 => 0xf0120202030 | 32 => 0x40103230c1c | 33 => 0x30000002020 | 34 => 0x132002012824 | _ => 0
private def r6Au (ri : Nat) : List Nat := match ri with | 1 => [181896,153224,180888,152216,105120,47776,104616,47272,181441,152769,180433,151761,68321,10977,67817,10473,181770,153098,180762,152090,104994,47650,104490,47146,181315,152643,180307,151635,68195,10851,67691,10347,103748,46404,67404,10060,102740,45396,66396,9052,103685,46341,67341,9997,102677,45333,66333,8989] | 2 => [181896,42792,181441,13609,152090,99170,151635,69987,100948,72220,43205,14477] | 3 => [181896,178312,181448,174280,177416,173832,50856,47272,50408,43240,46376,42792,181889,178305,181441,174273,177409,173825,18089,14505,17641,10473,13609,10025,152090,137754,151642,133722,135514,131930,119330,104994,118882,100962,102754,99170,152083,137747,151635,133715,135507,131923,86563,72227,86115,68195,69987,66403,119316,104980,118868,100948,102740,99156,86556,72220,86108,68188,69980,66396,50821,47237,50373,43205,46341,42757,18061,14477,17613,10445,13581,9997] | 4 => [181896,117384,173832,109320,152769,88257,144705,80193] | 5 => [181896,153224,180888,152216,181441,152769,180433,151761,181770,153098,180762,152090,181315,152643,180307,151635] | 6 => [181896,83784,180888,82776] | 7 => [181896,153224,173832,87816,141128,83784,180888,152216,172824,86808,140120,82776] | 8 => [181896,80193] | 9 => [181896,169184,173825,166097,178186,168218,180307,172579,177220,164508] | 10 => [181896,169184] | 11 => [181896,117384,173825,109313] | 12 => [181896,173832] | 13 => [181896,181441] | 14 => [181896,173832] | 15 => [181896,153224,181448,152776,181889,153217,181441,152769,180762,152090,180314,151642,180755,152083,180307,151635] | 16 => [181896,173832,180888,172824,153098,132938,152090,131930,87564,67404,86556,66396,18061,9997,17053,8989] | 17 => [181896,181448,104994,102754,72227,69987,18061,17613] | 19 => [181896,181448] | 20 => [181896,153224,181448,152776] | 21 => [181896,117384,181448,84680,116040,83784,181889,117377,181441,84673,116033,83777] | 22 => [181896,181448,181889,181441] | 23 => [181896,117384,181448,84680,116040,83784] | 24 => [181896,153224,178312,120968,146056,117384,181448,152776,174280,88264,142024,84680,177416,120072,173832,87816,109320,80648,144712,116040,141128,83784,108872,80200,181889,153217,178305,120961,146049,117377,181441,152769,174273,88257,142017,84673,177409,120065,173825,87809,109313,80641,144705,116033,141121,83777,108865,80193] | 25 => [181896,178312,181448,174280,177416,173832,181840,178256,180944,170192,176912,169744,181336,174168,180888,170136,172824,169240,177248,173664,176800,169632,172768,169184,18061,14477,17613,10445,13581,9997,18005,14421,17109,6357,13077,5909,17501,10333,17053,6301,8989,5405,13413,9829,12965,5797,8933,5349] | 26 => [181896,180888,9997,8989] | 27 => [181896,117384,181840,117328,66396,34140,66284,34028] | 28 => [181896,181441,152090,151635] | 29 => [181896,181448,5797,5349] | 30 => [181896,181840] | 31 => [181896,181448,181840,180944,181336,180888] | 32 => [181896,152090] | 33 => [181896,178312,181448,174280,177416,173832,181889,178305,181441,174273,177409,173825] | 34 => [181896,181441] | _ => []
private def r6FpD (ri : Nat) : Nat := match ri with | 1 => 0x212121212121 | 2 => 0x444444444444 | 3 => 0x696969696969 | 4 => 0x222222224242 | 5 => 0x21212121 | 6 => 0x2121222242 | 7 => 0x212123232363 | 8 => 0x222243434444 | 9 => 0x4444444444 | 10 => 0x234444454565 | 11 => 0x454546466666 | 12 => 0x224444454566 | 13 => 0x2222434344 | 14 => 0x222323434564 | 15 => 0x44444444 | 16 => 0x212144444444 | 17 => 0x464668686868 | 19 => 0x2344454565 | 20 => 0x242444464686 | 21 => 0x4646466666 | 22 => 0x234646676767 | 23 => 0x244747476687 | 24 => 0x484848488888 | 25 => 0x2121 | 26 => 0x212122224343 | 27 => 0x232323236565 | 28 => 0x454545456767 | 29 => 0x22224343 | 30 => 0x2223234464 | 31 => 0x222424244585 | 32 => 0x232345456666 | 33 => 0x222242 | 34 => 0x222223444465 | _ => 0
private def r6Cuts (ri : Nat) : List (Int × Nat × Nat × Int) := match ri with | 1 => [(46841931675,0x800800,0x800000800000080088080088880000008800008080,128)] | 2 => [(22944748365,0x880,0x8000000000000808800080008000000080000008800000080,256)] | 3 => [(229927486635,0x88800,0x888800000000000000000000000000008884,0)] | 4 => [(51175586385,0x888800,0x8000000000000008000000008008008888,0),(210474495,0x80880,0x8000800000000000800880008008800000000000000000008008800080080,0),(4818200310,0x80880,0x800000000000800880000008800000008000000000008008800008085,0),(340696125,0x80880,0x800000000000800880008008800000000000000000008008800000088,0),(2160770535,0x808008,0x8000000080008000000000008000000080008080808080008000008080800,0)] | 7 => [(134567398350,0x888800,0x800000000000800080000000000080008000000008008008881,0),(11771429670,0x888800,0x800000000000800080000000000080008000000008008008882,0),(23233961520,0x8008,0x8000808080808000800000808080000080000080808000000000008008800,0)] | 8 => [(21385117215,0x888000,0x80000000008008008088888,128),(29172673530,0x88,0x800000008000000880000000800080000080800080008000800080000,128)] | 10 => [(165269418930,0x8800,0x800000008000000000800080800000000000000880000000000008800,256)] | 11 => [(105777818685,0x808800,0x8000000000000000000000008000000880000000000008888,128)] | 12 => [(631423485,0x800000,0x800000000000080008080008000008008008008080,384),(128525720400,0x800000,0x800000000000080008080808000008008008008080,384),(215977115970,0x888800,0x8000000000000008000000008008008888,256),(57853230435,0x88888,0x80000008800000000000800080000000000080808,384)] | 14 => [(59720245200,0x88,0x8000800080008000800080008000800080008080800080008000800080000,0)] | 15 => [(48949705035,0x880088,0x800000008000000080000000800000008000800080808,0)] | 16 => [(988775865,0x88800,0x800000888800000000080008000000000008008800,0),(10314764460,0x808008,0x80008080808080008000008080804,0),(66111704505,0x808008,0x80000080000080808080000000008088804,0)] | 19 => [(208942119540,0x800080,0x8000800080000000000000000000000080008000880880008000800080080,256),(573524828415,0x88,0x8000800080808000800080008000800080008000800880008000800080000,0),(4544129205,0x88,0x8000800080808000800080008000800080008000804880008000800080000,0)] | 20 => [(311384144610,0x888800,0x80000000000000008000000000000088888,0)] | 21 => [(215521340265,0x808800,0x800080008000000000000000000080008000888880000000000008880,0),(12316543470,0x888800,0x88880000000000008888,0),(106375929660,0x888800,0x800000000000000000000000800088888,0),(1031173605,0x88088,0x80008000800000008000800000000000800000000000000080808,256)] | 22 => [(43680271635,0x88800,0x80008000800000000000080000000000000008880,256),(90501004440,0x88800,0x80008000800000000000000000000000000008888,256),(862460883900,0x80088,0x800080008000800080000000000000008000800080000,0)] | 24 => [(55351763775,0x888800,0x800000000000000000000000000088888,0),(109791976140,0x888800,0x80000000800088888,0)] | 27 => [(497928143790,0x808880,0x8000000000000000000000008000000080000000000808088,128)] | 28 => [(326618561115,0x880000,0x800000080000000000000008008808088880,384)] | 30 => [(252513368415,0x800000,0x800000000000000000000000008080808080808088888888888808000,128),(66612906360,0x808008,0x8000000000000000008080800080808080800000088080808,128)] | 31 => [(158581175445,0x880000,0x8000000000000008888888888888880,0),(50498736750,0x800008,0x8000000000000000008080808080808088808080808080800,128)] | 32 => [(538646630445,0x808,0x800000808000000080000880800080008000008080000000800000800,256),(469997118360,0x800088,0x800000008000000000000000000080008000808080008000800080000,0)] | 34 => [(10994642505,0x800000,0x800000000000000080088080888800008008008008000,256),(9073116360,0x800000,0x800000000000000080088080888880008008008008000,256),(400719211200,0x800000,0x800000000000000080088080888800008008808088000,256)] | _ => []
private def s6_1_0M (i : Nat) : Nat := tb 0xdef7bdef7bdef7bdef7bdef7adef38ddf76ad272def71dee0fdbb6d62d49def68dece6d976418820 5 32 i
private def s6_1_0VF (i : Nat) : Int := ti 0x36cdd99fee606f6f65dddce0007b7e5dcc0cee7bb30000db2ff7f6f3dbdc630ad7b7c2b5edee317b7bdbdede8a0b1f3dbec7cf6f4503dbdedef6fb1f2281ede8a07b7d8f9edef6f7b7bdbdedef6f7b7bdbdedef6f7b7bdbe52d2965a8ca596a32965a8ad45de729694b2d4652cb5194b2d456a2ef35a8ad45de6b51779ad45de6ef3791bc15e0af39782bce5e0af3979cbcf9e0af0579cbc15e72f0579cbce5e7cf3979cbcf9e72f3e79cbcf9e7d0e9 13 8192 3951 i
private def s6_1_0V (k a : Nat) : Int := if a < 27 then s6_1_0VF (k * 27 + a) else 0
private def s6_1_0 (k m : Nat) : Int := evalNat (s6_1_0M m) fun fi => s6_1_0V k fi
private def s6_3_0M (i : Nat) : Nat := tb 0xffffffffffffffffffffffffffffedcbfffafff9fff8fff7fff6fff5fff43210 4 16 i
private def s6_3_0VF (i : Nat) : Int := ti 0x1931598a57c8a759318ee27dbc8e40002a7cebb3ed4cfa6ff1931 14 16384 6449 i
private def s6_3_0V (k a : Nat) : Int := if a < 15 then s6_3_0VF (k * 15 + a) else 0
private def s6_3_0 (k m : Nat) : Int := evalNat (s6_3_0M m) fun fi => s6_3_0V k fi
private def s6_4_0M (i : Nat) : Nat := tb 0xce738ce737ce736ce735ce734ce672ce731ce60fce72ece72dcb32bcab29ce728ce4e6c972418820 5 32 i
private def s6_4_0VF (i : Nat) : Int := ti 0x64c9c85651c000577d93264cb12f6405910647413564c993245493d8c99196365521127a3193264c993264c99327aad3b964c9eab30e1a2e64c9a5662d53b964ca62c60d980e66bd93269598b560399af64c9de052119326d8d96b65ada5d65adb3165c1a5d5b3993465ada5d6cc59705b3993469756ce64d16ce64d15d16f95be55871932640996264c9902630982564c99ba62b596264c99a268fd8aa66dd93266e98ad62a99b764c9844688193262c986a61a98d861a99b363c18d8625d8c561a98d866cd8f0625d8c5636189763158976315a6f64b192c64b193267018a464c99c0679592664c99f565118a464c987f64f986f648193267d594461bd92064c997c63a1932 14 16384 6450 i
private def s6_4_0V (k a : Nat) : Int := if a < 25 then s6_4_0VF (k * 25 + a) else 0
private def s6_4_0 (k m : Nat) : Int := evalNat (s6_4_0M m) fun fi => s6_4_0V k fi
private def s6_5_0M (i : Nat) : Nat := tb 0x9249239248a192091f79d71b92491a9246589179165544d292491192440f90e90d30b2899249089241c69059040c2040 6 64 i
private def s6_5_0VF (i : Nat) : Int := ti 0x4a54a54a54a54a54a54a54a54a558558542858542858542842894a3c53c55223c55223c55225220004a54a54a54a54a54a54a54a54a54a54a54a54a54a54a54a54a54a533e60c4a560c4a533e4a54a54a560c33e4a533e4a560c4a54a54a54a54a54a54a54a54a54a54a54a54a54a546a4a54e04a546a4e04a54a54a557a4a53d04a557a3d04a54a54a557a4a53d04a557a3d04a54a54a55434a54074a55434074a5 12 4096 1189 i
private def s6_5_0V (k a : Nat) : Int := if a < 36 then s6_5_0VF (k * 36 + a) else 0
private def s6_5_0 (k m : Nat) : Int := evalNat (s6_5_0M m) fun fi => s6_5_0V k fi
private def s6_6_0M (i : Nat) : Nat := tb 0xf7bddf7bdcf6fdaf67d8f7bd7f7bd6f57d4f4fd2f7bd1f7a0ff3bcd62d49f7bc8f78e6f17c418820 5 32 i
private def s6_6_0VF (i : Nat) : Int := ti 0x621e4a5670d925369592500020ddc92992545b592592951ba3a1cda564960908f0d92564960dd930a1d045b5925362107a64959255221c3a5221bb170e9ef87579a33757930168cd04c70e9c9e5b61c3a7be1c9e5b6156dab8da3383094f468cd04c83094f43c8163d48198da811192565c192560ca1b8686192542499256369e2185c19706495429436992564961b87181180424992557aa0ca649592567ed89467ed90662517c965419266541a6e6499abe62517a264c98945f257a264c9d066bfd92668f595b6499abe68f595b548582c5fd17875fd19075e1d95d65399e565399bd679588a5e1da09681d7876575a09681da7e5ded9e56e198eb679588a6e198eb6b1573065358dd6535a2a637594163899956389931665598663758cd665d8dd65058cd665d81365ed99564859096655986648590963b992364e193764e197b64dd8df654993c65498de64f190e64dd8e2638d937637d8e2638d93a63c993c65318ec64f190e65318ec6585940 14 16384 6437 i
private def s6_6_0V (k a : Nat) : Int := if a < 30 then s6_6_0VF (k * 30 + a) else 0
private def s6_6_0 (k m : Nat) : Int := evalNat (s6_6_0M m) fun fi => s6_6_0V k fi
private def s6_7_0M (i : Nat) : Nat := tb 0xdef7adef79de377ddb75def74def73dcb71dc36fdef6edef6ddb36bdab69def68dece6d976418820 5 32 i
private def s6_7_0VF (i : Nat) : Int := ti 0x8f0ce06703f06708f07743f067056c6708f07743f067056c6707743a673256c67093a5ae670670 12 4096 1648 i
private def s6_7_0V (k a : Nat) : Int := if a < 27 then s6_7_0VF (k * 27 + a) else 0
private def s6_7_0 (k m : Nat) : Int := evalNat (s6_7_0M m) fun fi => s6_7_0V k fi
private def s6_8_0M (i : Nat) : Nat := tb 0xad6b5ad6b4ad6b5ad6b3ad6b5ad651ad6b5ad60fad6aead6adab2abaaaa9ad6a8ad4e6a96a418820 5 32 i
private def s6_8_0VF (i : Nat) : Int := ti 0xac18d323b417142aee2dd000158370d93f2294962477520b4538a04b20a55837f70b2a560d6506fad10355314975e5d4b6560da0356e980f8c20f1b4bdc7fe59bd36f560d4685a795838cb98a8466cfb77859ea58cb97a6466cfb729b937e62a0a6e4df9e167a94b682d14b453978e57456921153fd55282f8e574f3921153fce0a4c2915a382930a554a0be9a0187b61ececd5f415724545341610535a4cd958366d57c55aad441565145b5b152c55eb158355115c2560d5cd5a396a753156cd5081539560d45f590533158f94785f554c850e56e6560d72c4f69583 14 16384 5507 i
private def s6_8_0V (k a : Nat) : Int := if a < 21 then s6_8_0VF (k * 21 + a) else 0
private def s6_8_0 (k m : Nat) : Int := evalNat (s6_8_0M m) fun fi => s6_8_0V k fi
private def s6_9_0M (i : Nat) : Nat := tb 0xb5ad6b5ad5b5ad6b5a93b5ad2b5ad1b42cf7358bb5ad6b5acab5ad6b5928b5ac7b5ac6b16c418820 5 32 i
private def s6_9_0VF (i : Nat) : Int := ti 0x2945288b54a22d5288b54a22d45ab92a89512cb544b2d512cb544b2d65800a72e51768e07ef911c89e46590d5c8ad97214665da9e4cce4e25481414e45d43938fadad7f3b8726de210aa672300dc9c3e5b0c9225b9463afe573391 11 2048 913 i
private def s6_9_0V (k a : Nat) : Int := if a < 22 then s6_9_0VF (k * 22 + a) else 0
private def s6_9_0 (k m : Nat) : Int := evalNat (s6_9_0M m) fun fi => s6_9_0V k fi
private def s6_11_0M (i : Nat) : Nat := tb 0x8c6318c6308c6318c62f8c62e8c62d8c62c8c62b8c6318c62a8c6318c5288c6278c6268962418820 5 32 i
private def s6_11_0VF (i : Nat) : Int := ti 0x167c03a567c59f00e90002c0f59f167cb03ecf859f167c59f167c59f167c 14 16384 5756 i
private def s6_11_0V (k a : Nat) : Int := if a < 17 then s6_11_0VF (k * 17 + a) else 0
private def s6_11_0 (k m : Nat) : Int := evalNat (s6_11_0M m) fun fi => s6_11_0V k fi
private def s6_12_0M (i : Nat) : Nat := tb 0x9ce739ce739ce739ce739ce739ce519ce739ce0f9ce6e9ce6d9b26b9aa699ce689cce69966418820 5 32 i
private def s6_12_0VF (i : Nat) : Int := ti 0x7c089946e478d7372cb8000dd303459f965e43ebc881a2cfddc4c941d5143da82b295192211998c776422f9932eca163bb7bd81a997650b270f36c9f4a4aa954e897e5f1b9516b0af26bf33d1796b5853fad099e8bcb4d0a7298d2c70 13 8192 2957 i
private def s6_12_0V (k a : Nat) : Int := if a < 19 then s6_12_0VF (k * 19 + a) else 0
private def s6_12_0 (k m : Nat) : Int := evalNat (s6_12_0M m) fun fi => s6_12_0V k fi
private def s6_13_0M (i : Nat) : Nat := tb 0xd6b59d6b58d6b57d6b56d6b55d6b54d6b53d6b52d6b51d6a0fd3b4d62d49d6b48d68e6d174418820 5 32 i
private def s6_13_0VF (i : Nat) : Int := ti 0x1213bd77ad45c84da9b53495f36d5ccdb5730005f0be1e6c2d3cd0a0f3428220df9bf528 11 2048 815 i
private def s6_13_0V (k a : Nat) : Int := if a < 26 then s6_13_0VF (k * 26 + a) else 0
private def s6_13_0 (k m : Nat) : Int := evalNat (s6_13_0M m) fun fi => s6_13_0V k fi
private def s6_15_0M (i : Nat) : Nat := tb 0xe739be739ae7399c5ed5e7394e7393e73928c1eee738de738ce738b52507e7386e7385e738418820 5 32 i
private def s6_15_0VF (i : Nat) : Int := ti 0x20c6c4d8c2a6fedfd4c22b41682d82b2564aa6115a0b416c1592b25530000cb196a60e69cd2986d2ad15a369568ad0ec21f55cab90faae55d1cd0faae55c87d572ae8e64c9382702649c138293452cf59eb073e67cd4c1ec502a05a22af55ea60f6281502d1157aaf530c3d12a25442c2d85a98 11 2048 664 i
private def s6_15_0V (k a : Nat) : Int := if a < 28 then s6_15_0VF (k * 28 + a) else 0
private def s6_15_0 (k m : Nat) : Int := evalNat (s6_15_0M m) fun fi => s6_15_0V k fi
private def s6_16_0M (i : Nat) : Nat := tb 0xad6b5ad6b5ad6b5ad6b5ad6b5ad693ad6b59460fad6aead6adab2abaaaa9ad6a8ad4e6a96a418820 5 32 i
private def s6_16_0VF (i : Nat) : Int := ti 0x3cc4f300003cc9e62f310003ccbcc4f317983cc5e64f30798bcc1e62f32798bcc5e62bad734cad5ff2f31798aeb5cd32b5798bfe5e62e69734a4d9ff2f317fcd4b1e62f31798bbdde62ef7798b911e62ddd798bcc5bba9cf842bdade63085a49bdade6301e798c5ee0d917b8364ae1f66ce76fb339d754df6757b7da0d8f316fb3abe0d8f317d9bcc610ed99843b665ec90e9843b66610ef646ccc3a5b32d9988236661d2d9988243a58510cf77fb64dec6f31798c33ddfed93798bd8de62eff77fb591ec6f317b1c3f9e62f31 13 8192 3889 i
private def s6_16_0V (k a : Nat) : Int := if a < 21 then s6_16_0VF (k * 21 + a) else 0
private def s6_16_0 (k m : Nat) : Int := evalNat (s6_16_0M m) fun fi => s6_16_0V k fi
private def s6_17_0M (i : Nat) : Nat := tb 0x842108421084210842108421084210842107b9ac8420b8420a842098220784206842058420418820 5 32 i
private def s6_17_0VF (i : Nat) : Int := ti 0x5d5f84d005d6eb5a5c3f09a4dbaae09b33 9 512 208 i
private def s6_17_0V (k a : Nat) : Int := if a < 16 then s6_17_0VF (k * 16 + a) else 0
private def s6_17_0 (k m : Nat) : Int := evalNat (s6_17_0M m) fun fi => s6_17_0V k fi
private def s6_21_0M (i : Nat) : Nat := tb 0xb5ad5b5ad4b5ad3b5ad2b5ad1b5ad0b5acfb5aceb5acdb5accb5acb52507b5ac6b5ac5b5ac418820 5 32 i
private def s6_21_0VF (i : Nat) : Int := ti 0xac294994925c00055a55a2d694925c25c2b9bbbbbb3d455a2d62d677e1001002235195175175044ae53153149851750450457848c48c5a85314984983994a64a644c 12 4096 1232 i
private def s6_21_0V (k a : Nat) : Int := if a < 22 then s6_21_0VF (k * 22 + a) else 0
private def s6_21_0 (k m : Nat) : Int := evalNat (s6_21_0M m) fun fi => s6_21_0V k fi
private def s6_23_0M (i : Nat) : Nat := tb 0xa5293a5292a5291a5290a528fa528ea528da528ca528ba528aa5289a2287a5286a5285a528418820 5 32 i
private def s6_23_0VF (i : Nat) : Int := ti 0x1082101b670cd65ac86b8406d8db22f44ad643586b61668d6823848e82d059c3574a8d51a4641670ce1ab1286a8d23246544fa8881f4 11 2048 579 i
private def s6_23_0V (k a : Nat) : Int := if a < 20 then s6_23_0VF (k * 20 + a) else 0
private def s6_23_0 (k m : Nat) : Int := evalNat (s6_23_0M m) fun fi => s6_23_0V k fi
private def s6_24_0M (i : Nat) : Nat := tb 0x9ce729ce719ce709ce6f9ce6e9ce6d9ce6c9ce6b9ce6a9ce699ce689ce679ce669ce659ce6418820 5 32 i
private def s6_24_0VF (i : Nat) : Int := ti 0x52e0525d606891841aa5c4e05790006421269f4481a3152e52e52e52e 12 4096 1326 i
private def s6_24_0V (k a : Nat) : Int := if a < 19 then s6_24_0VF (k * 19 + a) else 0
private def s6_24_0 (k m : Nat) : Int := evalNat (s6_24_0M m) fun fi => s6_24_0V k fi
private def s6_25_0M (i : Nat) : Nat := tb 0xc2fc2ec2dc2cc2bc2ac29c28c27c26c25c24c23c22c21c207de75c6da6585d65544d24503ce34c2ca2481c61440c2040 6 64 i
private def s6_25_0VF (i : Nat) : Int := ti 0x52952952962a52900095052952995000052962a529529529529529529529529529428529529529a52529102529529529529529102529a525295295294285295295295295295295295bf27e27e59727e59759736527e5975973655973653655004935297d45297d45294bb5297d45294bb5294bb5296ed5297d45294bb5294bb5296ed5294bb5296ed5296ed529552529 12 4096 1321 i
private def s6_25_0V (k a : Nat) : Int := if a < 48 then s6_25_0VF (k * 48 + a) else 0
private def s6_25_0 (k m : Nat) : Int := evalNat (s6_25_0M m) fun fi => s6_25_0V k fi
private def s6_26_0M (i : Nat) : Nat := tb 0xc6318c6318c6318c6318c6317c6316c5714c4f12c6311c620fc3b0d62d49c6308c60e6c170418820 5 32 i
private def s6_26_0VF (i : Nat) : Int := ti 0xbd0882400017a19c797a15e840003a8d7a15e86f42827d7a15e8609f9c797a13a8d7a120917a15e857a18c8413830857a1b8297a12fa63216c4e3595e84c2150bd7a15e85b1304e17f050bd7a1b8297525e857a1235d30999ad7a170e57a12fb48d75e1a3555e8666b5ef17a15e857864c250ec5ef17a170e5e565e857a127acfa327adc013e8cf635e865575ddd7a15e865575ddd3417ff17cb7e7d7a15f2cf467e7d7a17f7d7a15ac56f85ac5d7e5be1ddb5e858915f397a15e858915f391c4597977461297a15dd18e461297a1459d7a1625171562516f45c556d260c58945bad8316c618945bad6f461856eb5c556c25bad8615c556c25b49460 14 16384 6049 i
private def s6_26_0V (k a : Nat) : Int := if a < 24 then s6_26_0VF (k * 24 + a) else 0
private def s6_26_0 (k m : Nat) : Int := evalNat (s6_26_0M m) fun fi => s6_26_0V k fi
private def s6_28_0M (i : Nat) : Nat := tb 0x8c6318c6318c6318c6318c6318c6318c63183dcd8c62c8c62b8c62a8c6298c6288c4e68962418820 5 32 i
private def s6_28_0VF (i : Nat) : Int := ti 0xb61b6100016c2b61b6100016c2b615b0d6f56c21055b0d6f420ab61 13 8192 2913 i
private def s6_28_0V (k a : Nat) : Int := if a < 17 then s6_28_0VF (k * 17 + a) else 0
private def s6_28_0 (k m : Nat) : Int := evalNat (s6_28_0M m) fun fi => s6_28_0V k fi
private def s6_29_0M (i : Nat) : Nat := tb 0x82081f82081e82081d82081c82081b82081a8208198208188178168158148138128118103ce34c2ca2481c61440c2040 6 64 i
private def s6_29_0VF (i : Nat) : Int := ti 0xa0d0da1b222854d4da9da0000fea06b9881ae61c0bd4a0cfea153c986ce61a9c6586ce61a9c65444f52d02decc30560aabb6b64d89b4e87aeb69ebd237af48debdbb29b35229bd7732a2f3c3d7732a2f3c3d79e67cd633d7 11 2048 983 i
private def s6_29_0V (k a : Nat) : Int := if a < 32 then s6_29_0VF (k * 32 + a) else 0
private def s6_29_0 (k m : Nat) : Int := evalNat (s6_29_0M m) fun fi => s6_29_0V k fi
private def s6_32_0M (i : Nat) : Nat := tb 0xa5294a5293a5294a4a91a5294a5290a52947b9aca528ba528aa5289a2287a5286a5285a528418820 5 32 i
private def s6_32_0VF (i : Nat) : Int := ti 0x4343f7bde1003784e10037bd840da1c40da1c4f5 8 256 131 i
private def s6_32_0V (k a : Nat) : Int := if a < 20 then s6_32_0VF (k * 20 + a) else 0
private def s6_32_0 (k m : Nat) : Int := evalNat (s6_32_0M m) fun fi => s6_32_0V k fi
private def s6_33_0M (i : Nat) : Nat := tb 0xa28a27a28a26a28a25a28a24a28a23a28a22a28a21a28a207de75c6da6585d65544d24503ce34c2ca2481c61440c2040 6 64 i
private def s6_33_0VF (i : Nat) : Int := ti 0x762ec5d8bb1762ec5d8bb1763d88003b1763864a4bb1763864a4bb17639f0733b1763864a4bb17639f0733b17639f0733b1763c7c21bb1 11 2048 945 i
private def s6_33_0V (k a : Nat) : Int := if a < 40 then s6_33_0VF (k * 40 + a) else 0
private def s6_33_0 (k m : Nat) : Int := evalNat (s6_33_0M m) fun fi => s6_33_0V k fi
private def s6_34_0M (i : Nat) : Nat := tb 0xb5ad6b5ad6b5ad6b5ad6b5ad5b5ad4b5ad3b5ad2b5ad1b5a0fb3acd62d49b5ac8b58e6b16c418820 5 32 i
private def s6_34_0VF (i : Nat) : Int := ti 0x7d74a0b0e7d77d742cd2fb8227f7d74b3afb7d77d77a060080e9ae7d7fae0007d7 12 4096 2007 i
private def s6_34_0V (k a : Nat) : Int := if a < 22 then s6_34_0VF (k * 22 + a) else 0
private def s6_34_0 (k m : Nat) : Int := evalNat (s6_34_0M m) fun fi => s6_34_0V k fi
private def r6Sos (ri : Nat) : List (Nat × (Nat → Nat → Int)) := match ri with | 1 => [(4,s6_1_0)] | 3 => [(1,s6_3_0)] | 4 => [(6,s6_4_0)] | 5 => [(3,s6_5_0)] | 6 => [(7,s6_6_0)] | 7 => [(1,s6_7_0)] | 8 => [(6,s6_8_0)] | 9 => [(3,s6_9_0)] | 11 => [(1,s6_11_0)] | 12 => [(3,s6_12_0)] | 13 => [(1,s6_13_0)] | 15 => [(3,s6_15_0)] | 16 => [(6,s6_16_0)] | 17 => [(1,s6_17_0)] | 21 => [(2,s6_21_0)] | 23 => [(2,s6_23_0)] | 24 => [(1,s6_24_0)] | 25 => [(2,s6_25_0)] | 26 => [(6,s6_26_0)] | 28 => [(1,s6_28_0)] | 29 => [(2,s6_29_0)] | 32 => [(1,s6_32_0)] | 33 => [(1,s6_33_0)] | 34 => [(1,s6_34_0)] | _ => []
private lemma r6_sym : r6Ids.all (fun ri => isSymLoopless 6 (r6Gr ri)) = true := by decide +kernel
private lemma r6_aut : ∀ c < 5, r6Ids.all (fun ri => ri / 7 != c || autListOk 6 (r6Gr ri) (r6Au ri)) = true := by
 intro c hc; interval_cases c <;> decide +kernel
private lemma r6_fp : r6Ids.all (fun ri => r6FpD ri == fpSubC (r6Gr ri) [0, 1, 2, 3, 4, 5]) = true := by decide +kernel
private lemma r6_nodup : (r6Ids.map r6FpD).Nodup := by decide +kernel
private lemma r6_rr : r6Ids.all (fun ri => (r6Cuts ri).all fun x => decide (x.2.2.2 = rrConstC (r6Gr ri) x.2.1)) = true := by decide +kernel
private lemma r6_bd : checkCutsBd r6Ids r6Cuts = true := by decide +kernel
private def b4_0Fp : Nat := fpSubC 0 [0, 1, 2, 3]
private def b4_1Fp : Nat := fpSubC 33622020 [0, 1, 2, 3]
private def b4_2Fp : Nat := fpSubC 50531340 [0, 1, 2, 3]
private def b4_3Fp : Nat := fpSubC 16777224 [0, 1, 2, 3]
private def b4_4Fp : Nat := fpSubC 50399244 [0, 1, 2, 3]
private def b4_5Fp : Nat := fpSubC 50333704 [0, 1, 2, 3]
private def b4_6Fp : Nat := fpSubC 117966856 [0, 1, 2, 3]
private def optAddMul (acc m : Int) (o : Option Int) (k : Int → Option Int) : Option Int :=
 match o with | none => none | some v => evalInt (acc + m * v) k

private def evalTotalC (g : Nat) : Option Int :=
 evalInt (evalEloC g + 380 * evalS0C (2 ^ 75) 32308 b0Fk b0Q g + 10488 * (evalS2C (2 ^ 55) 1122790 (adj8 0 0 1) b2_0Fk b2_0Q g + evalS2C (2 ^ 57) 3266788 (adj8 258 0 1) b2_1Fk b2_1Q g)) fun a0 =>
 optAddMul a0 255024 (evalS4C 0 b4_0Fp b4_0Auts b4_0Fk b4_0Col 1024 13 (-500 : Int) g) fun a1 =>
 optAddMul a1 255024 (evalS4C 33622020 b4_1Fp b4_1Auts b4_1Fk b4_1Col 8192 40 (-2062 : Int) g) fun a2 =>
 optAddMul a2 255024 (evalS4C 50531340 b4_2Fp b4_2Auts b4_2Fk b4_2Col 8192 24 (-2796 : Int) g) fun a3 =>
 optAddMul a3 255024 (evalS4C 16777224 b4_3Fp b4_3Auts b4_3Fk b4_3Col 4096 30 (-1547 : Int) g) fun a4 =>
 optAddMul a4 255024 (evalS4C 50399244 b4_4Fp b4_4Auts b4_4Fk b4_4Col 8192 41 (-3120 : Int) g) fun a5 =>
 optAddMul a5 255024 (evalS4C 50333704 b4_5Fp b4_5Auts b4_5Fk b4_5Col 8192 27 (-3018 : Int) g) fun a6 =>
 optAddMul a6 255024 (evalS4C 117966856 b4_6Fp b4_6Auts b4_6Fk b4_6Col 8192 16 (-2662 : Int) g) fun a7 =>
 optAddMul a7 1 (evalR6AllC r6Ids r6Gr r6Au r6FpD r6Cuts r6Sos g) some

private def checkTotalRange (lo hi : Nat) : Bool :=
 (List.range (hi - lo)).all fun d => evalNat (lo + d) fun i =>
   match evalTotalC (g8Get i) with | some v => decide (v < 0) | none => false
set_option maxHeartbeats 0 in
private lemma total_chunks : ∀ c < 69, checkTotalRange (6 * c) (min (6 * c + 6) 410) = true := by
 intro c hc; interval_cases c <;> decide +kernel
private lemma total_all_neg (i : Fin 410) : ∃ v : Int, evalTotalC (g8Get i.val) = some v ∧ v < 0 := by
 have h := total_chunks (i.val / 6) (by have := i.isLt; omega)
 unfold checkTotalRange at h; simp only [List.all_eq_true, List.mem_range, evalNat_eq] at h
 have h3 := h (i.val - 6 * (i.val / 6)) (by have := i.isLt; omega)
 rw [Nat.add_sub_cancel' (by omega)] at h3
 cases he : evalTotalC (g8Get i.val) with | none => simp [he] at h3 | some v => simp only [he, decide_eq_true_eq] at h3; exact ⟨v, rfl, h3⟩
private noncomputable def F_total (G : SimpleGraph (Fin 8)) : Int :=
 (194 * 1730520 : Int) * F_elo G +
 380 * (∑ k : Fin 2, F_sos8 (s := 0) (d := 4) rfl (graphOfNat 0 0) (fun G' S => b0Vf k.val (b0Fk (fk0N G' S))) G) +
 10488 * ((∑ k : Fin 24, F_sos8 (s := 2) (d := 3) rfl (graphOfNat 2 0) (fun G' S => b2_0Vf k.val (b2_0Fk (fk2N G' (Fin.castLEEmb (by decide)) S))) G) +
          (∑ k : Fin 30, F_sos8 (s := 2) (d := 3) rfl (graphOfNat 2 258) (fun G' S => b2_1Vf k.val (b2_1Fk (fk2N G' (Fin.castLEEmb (by decide)) S))) G)) +
 255024 * ((∑ k : Fin 13, F_sos8 (s := 4) (d := 2) rfl (graphOfNat 4 0) (fun G' S => decCol 1024 (-500 : Int) b4_0Col k.val (b4_0Fk (fk4N G' (Fin.castLEEmb (by decide)) S))) G) +
           (∑ k : Fin 40, F_sos8 (s := 4) (d := 2) rfl (graphOfNat 4 33622020) (fun G' S => decCol 8192 (-2062 : Int) b4_1Col k.val (b4_1Fk (fk4N G' (Fin.castLEEmb (by decide)) S))) G) +
           (∑ k : Fin 24, F_sos8 (s := 4) (d := 2) rfl (graphOfNat 4 50531340) (fun G' S => decCol 8192 (-2796 : Int) b4_2Col k.val (b4_2Fk (fk4N G' (Fin.castLEEmb (by decide)) S))) G) +
           (∑ k : Fin 30, F_sos8 (s := 4) (d := 2) rfl (graphOfNat 4 16777224) (fun G' S => decCol 4096 (-1547 : Int) b4_3Col k.val (b4_3Fk (fk4N G' (Fin.castLEEmb (by decide)) S))) G) +
           (∑ k : Fin 41, F_sos8 (s := 4) (d := 2) rfl (graphOfNat 4 50399244) (fun G' S => decCol 8192 (-3120 : Int) b4_4Col k.val (b4_4Fk (fk4N G' (Fin.castLEEmb (by decide)) S))) G) +
           (∑ k : Fin 27, F_sos8 (s := 4) (d := 2) rfl (graphOfNat 4 50333704) (fun G' S => decCol 8192 (-3018 : Int) b4_5Col k.val (b4_5Fk (fk4N G' (Fin.castLEEmb (by decide)) S))) G) +
           (∑ k : Fin 16, F_sos8 (s := 4) (d := 2) rfl (graphOfNat 4 117966856) (fun G' S => decCol 8192 (-2662 : Int) b4_6Col k.val (b4_6Fk (fk4N G' (Fin.castLEEmb (by decide)) S))) G)) +
 (r6Ids.map fun ri =>
   ((r6Cuts ri).map fun x => x.1 * F_cut6 (graphOfNat 6 (r6Gr ri)) (fun i => dec4 x.2.1 i.val) (fun m => dec4 x.2.2.1 (mask6OfBool m)) G).sum +
   ((r6Sos ri).map fun b => 5383840 * ∑ k : Fin b.1, F_sos8 (s := 6) (d := 1) rfl (graphOfNat 6 (r6Gr ri)) (fun G' S => b.2 k.val (fk6N G' (Fin.castLEEmb (by decide)) S)) G).sum).sum
private lemma list_sum_finset_swap {α β : Type} (L : List α) (T : Finset β) (f : α → β → Int) :
   (∑ x ∈ T, (L.map fun a => f a x).sum) = (L.map fun a => ∑ x ∈ T, f a x).sum := by
 induction L with
 | nil => simp
 | cons a as ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
private lemma list_sum_nonneg_of {α : Type} (L : List α) (f : α → Int) (h : ∀ a ∈ L, 0 ≤ f a) :
   0 ≤ (L.map f).sum := by
 induction L with
 | nil => simp
 | cons a as ih =>
   simp only [List.map_cons, List.sum_cons]
   exact add_nonneg (h a (List.mem_cons_self ..)) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))
private lemma sum_F_total_nonneg (H : SimpleGraph (Fin 24)) (he : 95 ≤ H.edgeFinset.card)
   (hbad : ∀ c : Fin 24 → Bool, 48 ≤ bad24 H c) :
   0 ≤ ∑ g : Fin 8 ↪ Fin 24, F_total (H.comap g) := by
 unfold F_total
 simp only [sum_add_distrib, ← mul_sum]
 have h_elo : 0 ≤ (194 * 1730520 : Int) * ∑ g : Fin 8 ↪ Fin 24, F_elo (H.comap g) :=
   mul_nonneg (by decide) (sum_elo_nonneg H he)
 have h_s0 : 0 ≤ (380 : Int) * ∑ g : Fin 8 ↪ Fin 24, ∑ k : Fin 2, F_sos8 (s := 0) (d := 4) rfl (graphOfNat 0 0) (fun G' S => b0Vf k.val (b0Fk (fk0N G' S))) (H.comap g) := by
   rw [Finset.sum_comm]; exact mul_nonneg (by decide) (sum_nonneg fun k _ => sum_sos8_nonneg rfl H (graphOfNat 0 0) _ (fun _ S => b0Vf k.val (b0Fk (fk0N H S))) (fun g S _ => by rw [fk0N_comap]))
 have h_s2_one : ∀ (sig nv : Nat) (fk : Nat → Nat) (vf : Nat → Nat → Int),
     0 ≤ ∑ g : Fin 8 ↪ Fin 24, ∑ k : Fin nv, F_sos8 (s := 2) (d := 3) rfl (graphOfNat 2 sig) (fun G' S => vf k.val (fk (fk2N G' (Fin.castLEEmb (by decide)) S))) (H.comap g) := by
   intro sig nv fk vf; rw [Finset.sum_comm]
   exact sum_nonneg fun k _ => sum_sos8_nonneg rfl H (graphOfNat 2 sig) _ (fun r S => vf k.val (fk (fk2N H r S))) (fun g S _ => by rw [fk2N_comap])
 have h_s4_one : ∀ (sig nv : Nat) (fk : Nat → Nat) (vf : Nat → Nat → Int),
     0 ≤ ∑ g : Fin 8 ↪ Fin 24, ∑ k : Fin nv, F_sos8 (s := 4) (d := 2) rfl (graphOfNat 4 sig) (fun G' S => vf k.val (fk (fk4N G' (Fin.castLEEmb (by decide)) S))) (H.comap g) := by
   intro sig nv fk vf; rw [Finset.sum_comm]
   exact sum_nonneg fun k _ => sum_sos8_nonneg rfl H (graphOfNat 4 sig) _ (fun r S => vf k.val (fk (fk4N H r S))) (fun g S _ => by rw [fk4N_comap])
 have h_r6 : 0 ≤ ∑ g : Fin 8 ↪ Fin 24, (r6Ids.map fun ri =>
     ((r6Cuts ri).map fun x => x.1 * F_cut6 (graphOfNat 6 (r6Gr ri)) (fun i => dec4 x.2.1 i.val) (fun m => dec4 x.2.2.1 (mask6OfBool m)) (H.comap g)).sum +
     ((r6Sos ri).map fun b => 5383840 * ∑ k : Fin b.1, F_sos8 (s := 6) (d := 1) rfl (graphOfNat 6 (r6Gr ri)) (fun G' S => b.2 k.val (fk6N G' (Fin.castLEEmb (by decide)) S)) (H.comap g)).sum).sum := by
   rw [list_sum_finset_swap]
   have hbd := checkCutsBd_sound r6_bd
   refine list_sum_nonneg_of r6Ids _ fun ri hri => ?_
   rw [sum_add_distrib, list_sum_finset_swap, list_sum_finset_swap]
   refine add_nonneg ?_ ?_
   · refine list_sum_nonneg_of (r6Cuts ri) _ fun x hx => ?_
     rw [← mul_sum]
     obtain ⟨hw, hp, hpo⟩ := hbd ri hri x hx
     exact mul_nonneg hw (sum_cut6_nonneg H hbad (graphOfNat 6 (r6Gr ri)) _ _ hp hpo)
   · refine list_sum_nonneg_of (r6Sos ri) _ fun b _ => ?_
     rw [← mul_sum, Finset.sum_comm]
     exact mul_nonneg (by decide) (sum_nonneg fun k _ => sum_sos8_nonneg rfl H (graphOfNat 6 (r6Gr ri)) _ (fun r S => b.2 k.val (fk6N H r S)) (fun g S _ => by rw [fk6N_comap]))
 have h2a := h_s2_one 0 24 b2_0Fk b2_0Vf
 have h2b := h_s2_one 258 30 b2_1Fk b2_1Vf
 have h40 := h_s4_one 0 13 b4_0Fk (decCol 1024 (-500 : Int) b4_0Col)
 have h41 := h_s4_one 33622020 40 b4_1Fk (decCol 8192 (-2062 : Int) b4_1Col)
 have h42 := h_s4_one 50531340 24 b4_2Fk (decCol 8192 (-2796 : Int) b4_2Col)
 have h43 := h_s4_one 16777224 30 b4_3Fk (decCol 4096 (-1547 : Int) b4_3Col)
 have h44 := h_s4_one 50399244 41 b4_4Fk (decCol 8192 (-3120 : Int) b4_4Col)
 have h45 := h_s4_one 50333704 27 b4_5Fk (decCol 8192 (-3018 : Int) b4_5Col)
 have h46 := h_s4_one 117966856 16 b4_6Fk (decCol 8192 (-2662 : Int) b4_6Col)
 linarith
private lemma sum_total_split {ι : Type} (T : Finset ι) (c1 c2 c3 c4 : Int)
   (e s0 a b f0 f1 f2 f3 f4 f5 f6 r : ι → Int) :
   (∑ π ∈ T, (c1 * e π + c2 * s0 π + c3 * (a π + b π) +
     c4 * (f0 π + f1 π + f2 π + f3 π + f4 π + f5 π + f6 π) + r π)) =
   c1 * (∑ π ∈ T, e π) + c2 * (∑ π ∈ T, s0 π) + c3 * ((∑ π ∈ T, a π) + (∑ π ∈ T, b π)) +
     c4 * ((∑ π ∈ T, f0 π) + (∑ π ∈ T, f1 π) + (∑ π ∈ T, f2 π) + (∑ π ∈ T, f3 π) +
       (∑ π ∈ T, f4 π) + (∑ π ∈ T, f5 π) + (∑ π ∈ T, f6 π)) + (∑ π ∈ T, r π) := by
 simp only [sum_add_distrib, ← mul_sum]
private lemma symm_F_total_canon_neg (i : Fin 410) :
   (∑ π : Equiv.Perm (Fin 8), F_total ((graphOfNat 8 (g8Get i.val)).comap π)) < 0 := by
 have hsym : isSymLoopless 8 (g8Get i.val) = true := by
   have h := sym8_ok; simp only [List.all_eq_true, List.mem_range] at h; exact h i.val i.isLt
 obtain ⟨val, hev, hlt⟩ := total_all_neg i
 unfold evalTotalC optAddMul at hev
 simp only [evalInt_eq] at hev
 cases h40 : evalS4C 0 b4_0Fp b4_0Auts b4_0Fk b4_0Col 1024 13 (-500 : Int) (g8Get i.val) with | none => simp [h40] at hev | some v0 =>
 simp only [h40] at hev
 cases h41 : evalS4C 33622020 b4_1Fp b4_1Auts b4_1Fk b4_1Col 8192 40 (-2062 : Int) (g8Get i.val) with | none => simp [h41] at hev | some v1 =>
 simp only [h41] at hev
 cases h42 : evalS4C 50531340 b4_2Fp b4_2Auts b4_2Fk b4_2Col 8192 24 (-2796 : Int) (g8Get i.val) with | none => simp [h42] at hev | some v2 =>
 simp only [h42] at hev
 cases h43 : evalS4C 16777224 b4_3Fp b4_3Auts b4_3Fk b4_3Col 4096 30 (-1547 : Int) (g8Get i.val) with | none => simp [h43] at hev | some v3 =>
 simp only [h43] at hev
 cases h44 : evalS4C 50399244 b4_4Fp b4_4Auts b4_4Fk b4_4Col 8192 41 (-3120 : Int) (g8Get i.val) with | none => simp [h44] at hev | some v4 =>
 simp only [h44] at hev
 cases h45 : evalS4C 50333704 b4_5Fp b4_5Auts b4_5Fk b4_5Col 8192 27 (-3018 : Int) (g8Get i.val) with | none => simp [h45] at hev | some v5 =>
 simp only [h45] at hev
 cases h46 : evalS4C 117966856 b4_6Fp b4_6Auts b4_6Fk b4_6Col 8192 16 (-2662 : Int) (g8Get i.val) with | none => simp [h46] at hev | some v6 =>
 simp only [h46] at hev
 cases hr6 : evalR6AllC r6Ids r6Gr r6Au r6FpD r6Cuts r6Sos (g8Get i.val) with | none => simp [hr6] at hev | some vr =>
 simp only [hr6, Option.some.injEq] at hev
 have hr6_eq : (r6Ids.map fun ri =>
     ((r6Cuts ri).map fun x => x.1 * ∑ π : Equiv.Perm (Fin 8), F_cut6 (graphOfNat 6 (r6Gr ri)) (fun j => dec4 x.2.1 j.val) (fun m => dec4 x.2.2.1 (mask6OfBool m)) ((graphOfNat 8 (g8Get i.val)).comap π)).sum +
     ((r6Sos ri).map fun b => 5383840 * ∑ k : Fin b.1, ∑ π : Equiv.Perm (Fin 8), F_sos8 (s := 6) (d := 1) rfl (graphOfNat 6 (r6Gr ri)) (fun G' S => b.2 k.val (fk6N G' (Fin.castLEEmb (by decide)) S)) ((graphOfNat 8 (g8Get i.val)).comap π)).sum).sum = vr := by
   have h1 := r6_sym; have h3 := r6_fp; have h5 := r6_rr
   simp only [List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at h1 h3 h5
   have h2 : ∀ ri ∈ r6Ids, autListOk 6 (r6Gr ri) (r6Au ri) = true := fun ri h => by
     have h4 := r6_aut (ri / 7) ((by decide : ∀ ri ∈ r6Ids, ri / 7 < 5) ri h); simp only [List.all_eq_true] at h4; simpa using h4 ri h
   exact evalR6AllC_eq r6Ids r6Gr r6Au r6FpD r6Cuts r6Sos h1 h2 h3 r6_nodup h5 hsym hr6
 have hr6_swap : (∑ π : Equiv.Perm (Fin 8), (r6Ids.map fun ri =>
     ((r6Cuts ri).map fun x => x.1 * F_cut6 (graphOfNat 6 (r6Gr ri)) (fun j => dec4 x.2.1 j.val) (fun m => dec4 x.2.2.1 (mask6OfBool m)) ((graphOfNat 8 (g8Get i.val)).comap π)).sum +
     ((r6Sos ri).map fun b => 5383840 * ∑ k : Fin b.1, F_sos8 (s := 6) (d := 1) rfl (graphOfNat 6 (r6Gr ri)) (fun G' S => b.2 k.val (fk6N G' (Fin.castLEEmb (by decide)) S)) ((graphOfNat 8 (g8Get i.val)).comap π)).sum).sum) = vr := by
   rw [list_sum_finset_swap, ← hr6_eq]
   refine congrArg List.sum (List.map_congr_left fun ri _ => ?_)
   rw [sum_add_distrib, list_sum_finset_swap, list_sum_finset_swap]
   refine congrArg₂ (· + ·) (congrArg List.sum (List.map_congr_left fun x _ => ?_))
     (congrArg List.sum (List.map_congr_left fun b _ => ?_))
   · rw [← mul_sum]
   · rw [← mul_sum, Finset.sum_comm]
 unfold F_total
 rw [sum_total_split]
 rw [evalEloC_eq hsym, hr6_swap]
 have hs0 : (∑ π : Equiv.Perm (Fin 8), ∑ k : Fin 2, F_sos8 (s := 0) (d := 4) rfl (graphOfNat 0 0) (fun G' S => b0Vf k.val (b0Fk (fk0N G' S))) ((graphOfNat 8 (g8Get i.val)).comap π)) = evalS0C (2 ^ 75) 32308 b0Fk b0Q (g8Get i.val) := by
   rw [Finset.sum_comm]; exact b0_eval hsym
 have hs20 : (∑ π : Equiv.Perm (Fin 8), ∑ k : Fin 24, F_sos8 (s := 2) (d := 3) rfl (graphOfNat 2 0) (fun G' S => b2_0Vf k.val (b2_0Fk (fk2N G' (Fin.castLEEmb (by decide)) S))) ((graphOfNat 8 (g8Get i.val)).comap π)) = evalS2C (2 ^ 55) 1122790 (adj8 0 0 1) b2_0Fk b2_0Q (g8Get i.val) := by
   rw [Finset.sum_comm]; exact b2_0_eval hsym
 have hs21 : (∑ π : Equiv.Perm (Fin 8), ∑ k : Fin 30, F_sos8 (s := 2) (d := 3) rfl (graphOfNat 2 258) (fun G' S => b2_1Vf k.val (b2_1Fk (fk2N G' (Fin.castLEEmb (by decide)) S))) ((graphOfNat 8 (g8Get i.val)).comap π)) = evalS2C (2 ^ 57) 3266788 (adj8 258 0 1) b2_1Fk b2_1Q (g8Get i.val) := by
   rw [Finset.sum_comm]; exact b2_1_eval hsym
 have hs40 : (∑ π : Equiv.Perm (Fin 8), ∑ k : Fin 13, F_sos8 (s := 4) (d := 2) rfl (graphOfNat 4 0) (fun G' S => decCol 1024 (-500 : Int) b4_0Col k.val (b4_0Fk (fk4N G' (Fin.castLEEmb (by decide)) S))) ((graphOfNat 8 (g8Get i.val)).comap π)) = v0 := by
   rw [Finset.sum_comm]; exact b4_0_eval hsym h40
 have hs41 : (∑ π : Equiv.Perm (Fin 8), ∑ k : Fin 40, F_sos8 (s := 4) (d := 2) rfl (graphOfNat 4 33622020) (fun G' S => decCol 8192 (-2062 : Int) b4_1Col k.val (b4_1Fk (fk4N G' (Fin.castLEEmb (by decide)) S))) ((graphOfNat 8 (g8Get i.val)).comap π)) = v1 := by
   rw [Finset.sum_comm]; exact b4_1_eval hsym h41
 have hs42 : (∑ π : Equiv.Perm (Fin 8), ∑ k : Fin 24, F_sos8 (s := 4) (d := 2) rfl (graphOfNat 4 50531340) (fun G' S => decCol 8192 (-2796 : Int) b4_2Col k.val (b4_2Fk (fk4N G' (Fin.castLEEmb (by decide)) S))) ((graphOfNat 8 (g8Get i.val)).comap π)) = v2 := by
   rw [Finset.sum_comm]; exact b4_2_eval hsym h42
 have hs43 : (∑ π : Equiv.Perm (Fin 8), ∑ k : Fin 30, F_sos8 (s := 4) (d := 2) rfl (graphOfNat 4 16777224) (fun G' S => decCol 4096 (-1547 : Int) b4_3Col k.val (b4_3Fk (fk4N G' (Fin.castLEEmb (by decide)) S))) ((graphOfNat 8 (g8Get i.val)).comap π)) = v3 := by
   rw [Finset.sum_comm]; exact b4_3_eval hsym h43
 have hs44 : (∑ π : Equiv.Perm (Fin 8), ∑ k : Fin 41, F_sos8 (s := 4) (d := 2) rfl (graphOfNat 4 50399244) (fun G' S => decCol 8192 (-3120 : Int) b4_4Col k.val (b4_4Fk (fk4N G' (Fin.castLEEmb (by decide)) S))) ((graphOfNat 8 (g8Get i.val)).comap π)) = v4 := by
   rw [Finset.sum_comm]; exact b4_4_eval hsym h44
 have hs45 : (∑ π : Equiv.Perm (Fin 8), ∑ k : Fin 27, F_sos8 (s := 4) (d := 2) rfl (graphOfNat 4 50333704) (fun G' S => decCol 8192 (-3018 : Int) b4_5Col k.val (b4_5Fk (fk4N G' (Fin.castLEEmb (by decide)) S))) ((graphOfNat 8 (g8Get i.val)).comap π)) = v5 := by
   rw [Finset.sum_comm]; exact b4_5_eval hsym h45
 have hs46 : (∑ π : Equiv.Perm (Fin 8), ∑ k : Fin 16, F_sos8 (s := 4) (d := 2) rfl (graphOfNat 4 117966856) (fun G' S => decCol 8192 (-2662 : Int) b4_6Col k.val (b4_6Fk (fk4N G' (Fin.castLEEmb (by decide)) S))) ((graphOfNat 8 (g8Get i.val)).comap π)) = v6 := by
   rw [Finset.sum_comm]; exact b4_6_eval hsym h46
 rw [hs0, hs20, hs21, hs40, hs41, hs42, hs43, hs44, hs45, hs46]
 linarith
private lemma symm_F_total_neg (G : SimpleGraph (Fin 8)) (hG : G.CliqueFree 3) :
   (∑ π : Equiv.Perm (Fin 8), F_total (G.comap π)) < 0 := by
 obtain ⟨i, ρ, rfl⟩ := canon8_exists G hG
 have hreidx : (∑ π : Equiv.Perm (Fin 8), F_total (((graphOfNat 8 (g8Get i.val)).comap ρ).comap π)) =
     ∑ π : Equiv.Perm (Fin 8), F_total ((graphOfNat 8 (g8Get i.val)).comap π) := by
   refine Fintype.sum_equiv (Equiv.mulLeft ρ) _ _ fun π => ?_
   congr 1
 rw [hreidx]; exact symm_F_total_canon_neg i
end Le7H3Proof

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
 intro H hmax _ _ _ h95 _ _ _ _ _ _ _ _ _ _
 by_contra hno
 push Not at hno
 have hbad : ∀ c : Fin 24 → Bool, 48 ≤ bad24 H c := fun c => by
   have hgt : 46 < bad24 H c := hno c
   have hev := bad24_even H c
   omega
 have hnn : 0 ≤ ∑ g : Fin 8 ↪ Fin 24, F_total (H.comap g) := sum_F_total_nonneg H h95 hbad
 have hsym := sum_emb_symm H F_total
 have hneg_each : ∀ g ∈ (Finset.univ : Finset (Fin 8 ↪ Fin 24)),
     (∑ π : Equiv.Perm (Fin 8), F_total ((H.comap g).comap π)) < 0 := fun g _ =>
   symm_F_total_neg (H.comap g) (comap_cliqueFree g hmax.1)
 have hne : (Finset.univ : Finset (Fin 8 ↪ Fin 24)).Nonempty :=
   ⟨Fin.castLEEmb (by decide : 8 ≤ 24), Finset.mem_univ _⟩
 have hlt : (∑ g : Fin 8 ↪ Fin 24, ∑ π : Equiv.Perm (Fin 8), F_total ((H.comap g).comap π)) < 0 := by
   have h := Finset.sum_lt_sum_of_nonempty hne (f := fun g : Fin 8 ↪ Fin 24 => ∑ π : Equiv.Perm (Fin 8), F_total ((H.comap g).comap π)) (g := fun _ => (0 : Int)) hneg_each
   simpa using h
 omega
