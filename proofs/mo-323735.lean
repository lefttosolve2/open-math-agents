import OMAStatements.S_mo_323735
import Mathlib

namespace OMA.S_mo_323735

lemma embeds_iff_aux {m n k : ℕ} (p : LogGraph m k) (h : LogGraph n k) (f : Fin m → Fin n) :
    Embeds p h f ↔ ∀ i, stageOK p h f i := by
  constructor
  · rintro ⟨hinj, htag, harc⟩ i
    refine ⟨htag i, fun j hji hfe => ?_, fun j _ key => ⟨harc j i key, harc i j key⟩⟩
    exact (ne_of_lt hji) (hinj hfe)
  · intro hs
    refine ⟨?_, fun i => (hs i).1, ?_⟩
    · intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (hs j).2.1 i hlt hij
      · exact (hs i).2.1 j hgt hij.symm
    · intro i j key
      rcases le_total i j with hle | hle
      · exact ((hs j).2.2 i hle key).1
      · exact ((hs i).2.2 j hle key).2

lemma mem_embeddings_aux {m n k : ℕ} (p : LogGraph m k) (h : LogGraph n k) (f : Fin m → Fin n)
    (hf : f ∈ embeddings p h) : Embeds p h f := by
  classical
  unfold embeddings at hf
  exact (Finset.mem_filter.mp hf).2

lemma self_mem_pool_aux {m n k : ℕ} (p : LogGraph m k) (h : LogGraph n k) (f : Fin m → Fin n)
    (hf : Embeds p h f) (i : Fin m) (s : Probe m k) (hj : justified p i s) :
    f i ∈ pool p h f i s := by
  classical
  obtain ⟨hinj, htag, harc⟩ := hf
  unfold pool
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, htag i, ?_⟩
  cases s with
  | tagOnly => trivial
  | loopAt key =>
    have hj' : 0 < p.arcs i i key := hj
    exact lt_of_lt_of_le hj' (harc i i key)
  | fromEarlier j key =>
    have hj' : j < i ∧ 0 < p.arcs j i key := hj
    exact lt_of_lt_of_le hj'.2 (harc j i key)
  | toEarlier j key =>
    have hj' : j < i ∧ 0 < p.arcs i j key := hj
    exact lt_of_lt_of_le hj'.2 (harc i j key)

lemma traces_card_mul_aux {m n k d : ℕ} (p : LogGraph m k) (h : LogGraph n k)
    (select : (Fin m → Fin n) → Fin m → Probe m k) (pick : Picker m n d)
    (hj : ∀ f i, justified p i (select f i))
    (huniform : ∀ f i v, v ∈ pool p h f i (select f i) →
      (Finset.univ.filter (fun z => pick f i z = some v)).card *
        (pool p h f i (select f i)).card = d)
    (f : Fin m → Fin n) (hf : Embeds p h f) :
    (traces pick f).card * (∏ i, (pool p h f i (select f i)).card) = d ^ m := by
  unfold traces
  rw [Fintype.card_piFinset, ← Finset.prod_mul_distrib]
  have hstage : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      (tickets pick f i).card * (pool p h f i (select f i)).card = d := by
    intro i _
    exact huniform f i (f i) (self_mem_pool_aux p h f hf i _ (hj f i))
  rw [Finset.prod_congr rfl hstage, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma trace_determines_aux {m n d : ℕ} (pick : Picker m n d) (hc : Causal pick)
    (f g : Fin m → Fin n) (t : Fin m → Fin d)
    (hf : t ∈ traces pick f) (hg : t ∈ traces pick g) : f = g := by
  have hf' : ∀ i, pick f i (t i) = some (f i) := by
    intro i
    have h1 := (Fintype.mem_piFinset.mp hf) i
    unfold tickets at h1
    exact (Finset.mem_filter.mp h1).2
  have hg' : ∀ i, pick g i (t i) = some (g i) := by
    intro i
    have h1 := (Fintype.mem_piFinset.mp hg) i
    unfold tickets at h1
    exact (Finset.mem_filter.mp h1).2
  funext i
  refine WellFoundedLT.induction (motive := fun i => f i = g i) i (fun i ih => ?_)
  have h1 := hc f g i ih (t i)
  rw [hf' i, hg' i] at h1
  exact Option.some.inj h1

lemma final_bound_aux {m n k d : ℕ} (p : LogGraph m k) (h : LogGraph n k)
    (select : (Fin m → Fin n) → Fin m → Probe m k) (pick : Picker m n d)
    (cap : Fin m → ℕ) (hc : Causal pick)
    (hj : ∀ f i, justified p i (select f i))
    (huniform : ∀ f i v, v ∈ pool p h f i (select f i) →
      (Finset.univ.filter (fun z => pick f i z = some v)).card *
        (pool p h f i (select f i)).card = d)
    (hcap : ∀ f i, (pool p h f i (select f i)).card ≤ cap i) :
    (embeddings p h).card * d ^ m ≤
      ((embeddings p h).biUnion (traces pick)).card * (∏ i, cap i) := by
  have hdisj : ∀ f ∈ embeddings p h, ∀ g ∈ embeddings p h, f ≠ g →
      Disjoint (traces pick f) (traces pick g) := by
    intro f _ g _ hne
    rw [Finset.disjoint_left]
    intro t htf htg
    exact hne (trace_determines_aux pick hc f g t htf htg)
  rw [Finset.card_biUnion hdisj, Finset.sum_mul]
  calc (embeddings p h).card * d ^ m = ∑ _f ∈ embeddings p h, d ^ m := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = ∑ f ∈ embeddings p h,
          (traces pick f).card * (∏ i, (pool p h f i (select f i)).card) := by
        refine Finset.sum_congr rfl (fun f hf => ?_)
        rw [traces_card_mul_aux p h select pick hj huniform f (mem_embeddings_aux p h f hf)]
    _ ≤ ∑ f ∈ embeddings p h, (traces pick f).card * ∏ i, cap i := by
        refine Finset.sum_le_sum (fun f _ => Nat.mul_le_mul_left _ ?_)
        exact Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => hcap f i)

end OMA.S_mo_323735

theorem OMA.solution : type_of% @OMA.S_mo_323735.main := by
  intro m n k d p h select pick cap hc hj huniform hcap
  refine ⟨fun f => OMA.S_mo_323735.embeds_iff_aux p h f, ?_, ?_, ?_⟩
  · intro f hf
    exact OMA.S_mo_323735.traces_card_mul_aux p h select pick hj huniform f
      (OMA.S_mo_323735.mem_embeddings_aux p h f hf)
  · rw [Finset.sum_congr rfl (fun f hf =>
      OMA.S_mo_323735.traces_card_mul_aux p h select pick hj huniform f
        (OMA.S_mo_323735.mem_embeddings_aux p h f hf)), Finset.sum_const, smul_eq_mul]
  · exact OMA.S_mo_323735.final_bound_aux p h select pick cap hc hj huniform hcap
