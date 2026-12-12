import FormalConjectures.ErdosProblems.«827»
import Mathlib.Data.Nat.Choose.Bounds

section
open Erdos827 EuclideanGeometry Finset Asymptotics Filter
open scoped Classical

private abbrev OC := OnCircleOfRadius

private lemma req {T : Finset ℝ²} (hT : #T = 3) {r s : ℝ} (hr : OC T r) (hs : OC T s) : r = s := by
  obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < #T)
  obtain ⟨a, b, hab, hE⟩ := card_eq_two.1 (show #(T.erase x) = 2 by have := card_erase_add_one hx; omega)
  have hT' : insert x {a, b} = T := by rw [← hE, insert_erase hx]
  obtain ⟨c, hc⟩ := hT' ▸ hr; obtain ⟨d, hd⟩ := hT' ▸ hs
  by_cases hcd : c = d
  · exact (hc x (by simp)).symm.trans (hcd ▸ hd x (by simp))
  · have := eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hcd hab
      (hc a (by simp)) (hc b (by simp)) (hc x (by simp)) (hd a (by simp)) (hd b (by simp)) (hd x (by simp))
    exact ((notMem_erase x T) (by rw [hE]; rcases this with h | h <;> simp [h])).elim

private lemma n3 {X E : Finset ℝ²} (hX : NoFourConcyclic (X : Set ℝ²)) (hEX : E ⊆ X) (hE : #E = 2) {x y z : ℝ²}
    (hxX : x ∈ X) (hyX : y ∈ X) (hzX : z ∈ X) (hx : x ∉ E) (hy : y ∉ E) (hz : z ∉ E)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {r : ℝ} (h₁ : OC (insert x E) r) (h₂ : OC (insert y E) r) (h₃ : OC (insert z E) r) : False := by
  have nc {u v c : ℝ²} (huX : u ∈ X) (hvX : v ∈ X) (hu : u ∉ E) (hv : v ∉ E) (huv : u ≠ v)
      (huc : ∀ w ∈ insert u E, dist w c = r) (hvc : ∀ w ∈ insert v E, dist w c = r) : False :=
    hX (↑(insert u (insert v E)) : Set ℝ²)
      (fun w hw => by simp only [mem_coe, mem_insert] at hw; rcases hw with rfl | rfl | hw; exacts [huX, hvX, hEX hw])
      (by rw [Set.ncard_coe_finset, card_insert_of_notMem (by simp [huv, hu]), card_insert_of_notMem hv, hE])
      ⟨c, r, fun w hw => by simp only [mem_coe, mem_insert] at hw; rcases hw with rfl | hw; exact huc _ (mem_insert_self ..); exact hvc w (mem_insert.2 hw)⟩
  obtain ⟨c, hc⟩ := h₁; obtain ⟨d, hd⟩ := h₂; obtain ⟨e, he⟩ := h₃
  have hcd : c ≠ d := fun h => nc hxX hyX hx hy hxy hc (h ▸ hd)
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hE
  obtain h | h := eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hab hcd
    ((dist_comm _ _).trans (hc a (by simp))) ((dist_comm _ _).trans (hd a (by simp))) ((dist_comm _ _).trans (he a (by simp)))
    ((dist_comm _ _).trans (hc b (by simp))) ((dist_comm _ _).trans (hd b (by simp))) ((dist_comm _ _).trans (he b (by simp)))
  · exact nc hxX hzX hx hz hxz hc (h ▸ he)
  · exact nc hyX hzX hy hz hyz hd (h ▸ he)

private lemma tf {X : Type*} [Fintype X] {k : ℕ} (B : Finset (Fin k → X)) (i : Fin k)
    (h : ∀ f ∈ B, ∀ g ∈ B, ∀ t ∈ B, (∀ j, j ≠ i → f j = g j) → (∀ j, j ≠ i → f j = t j) → f ≠ g → f ≠ t → g ≠ t → False) :
    #B ≤ 2 * Fintype.card X ^ (k - 1) := by
  let res (g : Fin k → X) : {j : Fin k // j ≠ i} → X := fun j => g j; let fib f := B.filter (res · = f)
  calc #B ≤ #(univ.biUnion fib) := card_le_card fun g hg => mem_biUnion.2 ⟨res g, mem_univ _, by simp [fib, hg]⟩
    _ ≤ ∑ f, #(fib f) := card_biUnion_le
    _ ≤ ∑ _ : {j : Fin k // j ≠ i} → X, 2 := sum_le_sum fun f _ => by
        by_contra! hc; obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := two_lt_card_iff.1 hc
        obtain ⟨ha1, ha2⟩ := mem_filter.1 ha; obtain ⟨hb1, hb2⟩ := mem_filter.1 hb; obtain ⟨hc1, hc2⟩ := mem_filter.1 hc
        exact h a ha1 b hb1 c hc1 (fun j hj => congrFun (ha2.trans hb2.symm) ⟨j, hj⟩) (fun j hj => congrFun (ha2.trans hc2.symm) ⟨j, hj⟩) hab hac hbc
    _ = 2 * Fintype.card X ^ (k - 1) := by simp [Fintype.card_subtype_compl, Nat.mul_comm]

private lemma pb {k : ℕ} (hk : 1 ≤ k) : n k ≤ 6 * k ^ 6 := n_le fun X hcard hgen => by
  let img (f : Fin k → ↥X) (S : Finset (Fin k)) := S.image fun v => (f v : ℝ²)
  let dup (i j : Fin k) := (univ : Finset (Fin k → ↥X)).filter fun f => i ≠ j ∧ f i = f j
  let rep (T U : Finset (Fin k)) := (univ : Finset (Fin k → ↥X)).filter fun f => Function.Injective f ∧ T ≠ U ∧ ∃ r, OC (img f T) r ∧ OC (img f U) r
  let ρ := #X ^ (k - 1)
  have hdup (i j : Fin k) : #(dup i j) ≤ 2 * ρ := by
    dsimp [ρ]; rw [← Fintype.card_coe X]
    refine tf (dup i j) i fun f hf g hg _ _ hfg _ hne _ _ => hne (funext fun x => ?_)
    by_cases hx : x = i
    · subst x; exact (mem_filter.1 hf).2.2.trans ((hfg j (mem_filter.1 hf).2.1.symm).trans (mem_filter.1 hg).2.2.symm)
    · exact hfg x hx
  have hrep (T U : Finset (Fin k)) (hT : #T = 3) (hU : #U = 3) : #(rep T U) ≤ 2 * ρ := by
    by_cases hTU : T = U
    · subst hTU; simp [rep]
    obtain ⟨i, hiT, hiU⟩ := Finset.not_subset.1 fun h => hTU (eq_of_subset_of_card_le h (by omega))
    dsimp [ρ]; rw [← Fintype.card_coe X]
    refine tf (rep T U) i fun f hf g hg t ht hfg hft hnefg hneft hnegt => ?_
    obtain ⟨hfi, _, r, hfr, hfur⟩ := (mem_filter.1 hf).2; obtain ⟨hgi, _, s, hgs, hgus⟩ := (mem_filter.1 hg).2; obtain ⟨hti, _, q, htq, htuq⟩ := (mem_filter.1 ht).2
    have inj {a : Fin k → ↥X} (ha : Function.Injective a) : Function.Injective (fun v => (a v : ℝ²)) := fun _ _ h => ha (Subtype.ext h)
    have eqU {a : Fin k → ↥X} (ha : ∀ j, j ≠ i → f j = a j) : img f U = img a U := image_congr fun j hj => congrArg Subtype.val (ha j (ne_of_mem_of_not_mem hj hiU))
    have hUc : #(img f U) = 3 := (card_image_of_injective U (inj hfi)).trans hU
    have hrs := req hUc hfur ((eqU hfg).symm ▸ hgus); have hrq := req hUc hfur ((eqU hft).symm ▸ htuq); subst hrs; subst hrq
    let E := img f (T.erase i)
    have eqE {a : Fin k → ↥X} (ha : ∀ j, j ≠ i → f j = a j) : E = img a (T.erase i) := image_congr fun j hj => congrArg Subtype.val (ha j (mem_erase.1 hj).1)
    have hE : #E = 2 := by have := card_erase_add_one hiT; rw [show E = img f (T.erase i) from rfl, card_image_of_injective _ (inj hfi)]; omega
    have hEX : E ⊆ X := fun v hv => by obtain ⟨j, _, rfl⟩ := mem_image.1 hv; exact (f j).2
    have hnot {a : Fin k → ↥X} (ha : Function.Injective a) : (a i : ℝ²) ∉ img a (T.erase i) := fun h => let ⟨j, hj, hji⟩ := mem_image.1 h; (mem_erase.1 hj).1 (inj ha hji)
    have hne {a b : Fin k → ↥X} (he : ∀ j, j ≠ i → a j = b j) (hn : a ≠ b) : (a i : ℝ²) ≠ (b i : ℝ²) := fun hi => hn (funext fun j => if hj : j = i then hj ▸ Subtype.ext hi else he j hj)
    have hins (a : Fin k → ↥X) : insert (a i : ℝ²) (img a (T.erase i)) = img a T := by rw [show img a T = (insert i (T.erase i)).image (fun v => (a v : ℝ²)) by rw [insert_erase hiT], image_insert]
    exact n3 hgen.2 hEX hE (f i).2 (g i).2 (t i).2 (hnot hfi) ((eqE hfg).symm ▸ hnot hgi) ((eqE hft).symm ▸ hnot hti)
      (hne hfg hnefg) (hne hft hneft) (hne (fun j hj => (hfg j hj).symm.trans (hft j hj)) hnegt) ((hins f).symm ▸ hfr) ((eqE hfg).symm ▸ (hins g).symm ▸ hgs) ((eqE hft).symm ▸ (hins t).symm ▸ htq)
  let Ts := (univ : Finset (Fin k)).powersetCard 3
  let Bd := (univ : Finset (Fin k × Fin k)).biUnion fun w => dup w.1 w.2; let Br := (Ts ×ˢ Ts).biUnion fun w => rep w.1 w.2
  have hBd : #Bd ≤ k ^ 6 * (2 * ρ) :=
    (by simpa [Fintype.card_prod] using card_biUnion_le_card_mul (univ : Finset (Fin k × Fin k)) (fun w => dup w.1 w.2) (2 * ρ) (fun w _ => hdup w.1 w.2) : #Bd ≤ (k * k) * (2 * ρ)).trans
      (Nat.mul_le_mul_right _ (by rw [← pow_two]; exact Nat.pow_le_pow_right hk (by decide)))
  have hBr : #Br ≤ k ^ 6 * (2 * ρ) := by
    have hTs : #Ts ≤ k ^ 3 := by simpa [Ts, card_powersetCard] using Nat.choose_le_pow k 3
    have hP : #(Ts ×ˢ Ts) ≤ k ^ 6 := by rw [card_product, show k ^ 6 = k ^ 3 * k ^ 3 by ring]; exact Nat.mul_le_mul hTs hTs
    exact (card_biUnion_le_card_mul (Ts ×ˢ Ts) _ (2 * ρ) fun w hw => let ⟨h1, h2⟩ := mem_product.1 hw; hrep w.1 w.2 (mem_powersetCard.1 h1).2 (mem_powersetCard.1 h2).2).trans (Nat.mul_le_mul_right _ hP)
  have hlt : #(Bd ∪ Br) < #(univ : Finset (Fin k → ↥X)) := calc
    #(Bd ∪ Br) ≤ #Bd + #Br := card_union_le _ _
    _ ≤ k ^ 6 * (2 * ρ) + k ^ 6 * (2 * ρ) := Nat.add_le_add hBd hBr
    _ = 4 * k ^ 6 * ρ := by ring
    _ < #X * ρ := Nat.mul_lt_mul_of_pos_right (by rw [hcard]; have : 0 < k ^ 6 := Nat.pow_pos hk; omega) (by dsimp [ρ]; rw [hcard]; positivity)
    _ = #(univ : Finset (Fin k → ↥X)) := by simp only [card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, ρ, ← pow_succ']; congr 1; omega
  obtain ⟨f, -, hnot⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hfi : Function.Injective f := fun i j hij => by by_contra hne; exact hnot (mem_union_left _ (mem_biUnion.2 ⟨(i, j), mem_univ _, mem_filter.2 ⟨mem_univ _, hne, hij⟩⟩))
  have hinj : Function.Injective fun v => (f v : ℝ²) := fun _ _ h => hfi (Subtype.ext h)
  refine ⟨img f univ, fun p hp => let ⟨i, _, hi⟩ := mem_image.1 hp; hi ▸ (f i).2,
    by rw [show img f univ = univ.image _ from rfl, card_image_of_injective _ hinj, card_univ, Fintype.card_fin], fun Y hY Z hZ hy hz hyz r hr hs => ?_⟩
  obtain ⟨T, rfl⟩ := subset_univ_image_iff.1 hY; obtain ⟨U, rfl⟩ := subset_univ_image_iff.1 hZ
  exact hnot (mem_union_right _ (mem_biUnion.2 ⟨(T, U),
    mem_product.2 ⟨mem_powersetCard.2 ⟨subset_univ _, (card_image_of_injective T hinj).symm.trans hy⟩, mem_powersetCard.2 ⟨subset_univ _, (card_image_of_injective U hinj).symm.trans hz⟩⟩,
    mem_filter.2 ⟨mem_univ _, hfi, fun h => hyz (congrArg (img f) h), r, hr, hs⟩⟩))

theorem OMA.solution : type_of% @Erdos827.erdos_827.variants.martinez_roldan_pensado := IsBigO.of_bound 6 <| by
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)]
  exact_mod_cast (pb hk).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk (by decide)))

end
