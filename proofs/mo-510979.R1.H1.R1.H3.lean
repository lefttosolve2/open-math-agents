import OMAReductions.R_mo_510979_R1_H1_R1

namespace OMA.Trades27

open OMA.S_mo_510979

-- Tabulate the states of the explicit schedule, then certify coverage of each box.
private def vectorSwap {n : ℕ} (state : Vector (Fin n) n) (p : Fin n × Fin n) :
    Vector (Fin n) n :=
  Vector.ofFn fun i => state[(Equiv.swap p.1 p.2 i).val]

private theorem fold_vector {n : ℕ} (w : List (Fin n × Fin n))
    (state : Vector (Fin n) n) :
    (fun i : Fin n => (w.foldl vectorSwap state)[i.val]) =
      w.foldl (fun s p i => s (Equiv.swap p.1 p.2 i)) (fun i : Fin n => state[i.val]) := by
  induction w generalizing state with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.foldl_cons, ih]
    congr
    funext i
    simp [vectorSwap]

private def trace {n : ℕ} (w : List (Fin n × Fin n)) : List (Vector (Fin n) n) :=
  w.scanl vectorSwap (Vector.ofFn id)

private theorem trace_length {n : ℕ} (w : List (Fin n × Fin n)) :
    (trace w).length = w.length + 1 := by
  simp [trace]

private theorem trace_token {n : ℕ} (w : List (Fin n × Fin n)) (t : ℕ)
    (ht : t < (trace w).length) (i : Fin n) :
    ((trace w)[t]'ht)[i.val] = tokenAt w t i := by
  have hscan : (trace w)[t]'ht =
      (w.take t).foldl vectorSwap (Vector.ofFn id) := by
    exact List.getElem_scanl (f := vectorSwap) ht
  rw [hscan]
  have hf := congr_fun (fold_vector (w.take t) (Vector.ofFn id)) i
  simp only [Vector.getElem_ofFn] at hf
  unfold tokenAt
  exact hf

private def visitors {n : ℕ} (w : List (Fin n × Fin n)) (i : Fin n) : Finset (Fin n) :=
  ((trace w).map fun s => s[i.val]).toFinset

private theorem complete_of_visitors {n : ℕ} (w : List (Fin n × Fin n))
    (htrades : ∀ p ∈ w, p.1 ≠ p.2)
    (hvisitors : ∀ i, visitors w i = Finset.univ) : Complete w := by
  refine ⟨htrades, ?_⟩
  intro i j
  have hm : j ∈ visitors w i := by
    rw [hvisitors i]
    exact Finset.mem_univ j
  obtain ⟨state, hs, hv⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  obtain ⟨t, ht, hstate⟩ := List.getElem_of_mem hs
  refine ⟨⟨t, by simpa only [trace_length] using ht⟩, ?_⟩
  rw [← trace_token w t ht i, hstate]
  exact hv


private def schedule : List (Fin 27 × Fin 27) := [
  (1, 7), (3, 4), (8, 0), (2, 5), (3, 1), (7, 8), (4, 7), (5, 8), (2, 0), (6, 2),
  (2, 3), (8, 3), (2, 4), (1, 0), (1, 3), (2, 5), (5, 6), (8, 4), (7, 5), (4, 1),
  (5, 1), (1, 6), (0, 2), (0, 6), (3, 6), (0, 8), (8, 2), (4, 6), (4, 7), (0, 6),
  (3, 4), (7, 8), (3, 1), (7, 5), (5, 6), (0, 7), (21, 25), (23, 24), (20, 18), (22, 26),
  (23, 21), (25, 20), (24, 25), (26, 20), (22, 18), (19, 22), (22, 23), (20, 23), (22, 24), (21, 18),
  (21, 23), (22, 26), (26, 19), (20, 24), (25, 26), (24, 21), (26, 21), (21, 19), (18, 22), (18, 19),
  (23, 19), (18, 20), (20, 22), (24, 19), (24, 25), (18, 19), (23, 24), (25, 20), (23, 21), (25, 26),
  (26, 19), (18, 25), (4, 12), (3, 15), (0, 17), (5, 16), (1, 9), (2, 10), (8, 14), (6, 13),
  (7, 11), (6, 4), (8, 1), (7, 3), (2, 5), (8, 6), (4, 7), (1, 4), (5, 7), (2, 3),
  (0, 2), (2, 8), (7, 8), (2, 1), (6, 3), (6, 8), (2, 5), (5, 0), (7, 1), (4, 5),
  (1, 6), (5, 6), (6, 0), (3, 2), (3, 0), (8, 0), (3, 7), (7, 2), (1, 0), (1, 4),
  (3, 0), (8, 1), (4, 7), (8, 6), (4, 5), (5, 0), (3, 4), (25, 17), (23, 16), (21, 10),
  (24, 11), (26, 14), (22, 15), (18, 13), (19, 9), (20, 12), (12, 13), (14, 16), (9, 17), (11, 10),
  (14, 12), (13, 9), (16, 13), (10, 9), (11, 17), (15, 11), (11, 14), (9, 14), (11, 16), (12, 17),
  (12, 14), (11, 10), (10, 15), (9, 16), (13, 10), (16, 12), (10, 12), (12, 15), (17, 11), (17, 15),
  (14, 15), (17, 9), (9, 11), (16, 15), (16, 13), (17, 15), (14, 16), (13, 9), (14, 12), (13, 10),
  (10, 15), (17, 13), (19, 20), (26, 25), (21, 22), (23, 18), (26, 19), (20, 21), (25, 20), (18, 21),
  (23, 22), (24, 23), (23, 26), (21, 26), (23, 25), (19, 22), (19, 26), (23, 18), (18, 24), (21, 25),
  (20, 18), (25, 19), (18, 19), (19, 24), (22, 23), (22, 24), (26, 24), (22, 21), (21, 23), (25, 24),
  (25, 20), (22, 24), (26, 25), (20, 21), (26, 19), (20, 18), (18, 24), (22, 20), (4, 16), (7, 10),
  (3, 12), (1, 15), (8, 14), (1, 8), (0, 11), (2, 13), (6, 9), (3, 7), (0, 6), (1, 7),
  (5, 17), (2, 5), (0, 7), (5, 8), (3, 6), (1, 2), (4, 5), (5, 6), (1, 6), (0, 5),
  (3, 8), (3, 6), (2, 5), (2, 4), (0, 1), (2, 7), (0, 3), (2, 3), (5, 8), (3, 4),
  (4, 8), (4, 6), (1, 8), (1, 5), (0, 4), (0, 7), (1, 7), (4, 8), (2, 7), (7, 8),
  (9, 13), (15, 16), (14, 16), (14, 17), (11, 14), (10, 17), (9, 16), (12, 15), (9, 17), (12, 13),
  (11, 16), (9, 13), (10, 12), (15, 16), (10, 16), (11, 17), (10, 14), (11, 13), (0, 6), (10, 15),
  (11, 12), (12, 15), (9, 11), (10, 13), (12, 17), (16, 17), (9, 18), (11, 14), (9, 11), (14, 17),
  (9, 13), (14, 15), (10, 12), (14, 26), (13, 25), (13, 16), (9, 20), (12, 22), (17, 21), (15, 23),
  (10, 15), (15, 19), (13, 24), (24, 25), (18, 23), (20, 24), (21, 22), (18, 26), (18, 19), (19, 20),
  (19, 23), (21, 24), (21, 25), (20, 22), (21, 23), (3, 6), (18, 23), (18, 20), (21, 22), (24, 26),
  (18, 26), (19, 25), (23, 26), (20, 26), (22, 26), (21, 24), (24, 25), (20, 24), (20, 21), (19, 23),
  (18, 23), (23, 25), (19, 25), (19, 20), (13, 14), (24, 25), (12, 15), (19, 22), (22, 25), (16, 17),
  (21, 22), (18, 26), (11, 14), (10, 16), (12, 16), (12, 13), (9, 12), (15, 17), (11, 16), (12, 15),
  (9, 16), (9, 10), (14, 15), (11, 13), (9, 11), (22, 26), (10, 15), (16, 17), (11, 14), (11, 17),
  (10, 17), (2, 4), (13, 17), (13, 16), (10, 13), (9, 17), (12, 14), (10, 14), (10, 11), (9, 14),
  (12, 15)
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certificate : ∃ w : List (Fin 27 × Fin 27), w.length = (27 : ℕ).choose 2 ∧ Complete w := by
  refine ⟨schedule, by decide, complete_of_visitors schedule (by decide) ?_⟩
  intro i
  fin_cases i <;> decide +kernel

end OMA.Trades27

theorem OMA.solution : OMA.R_mo_510979_R1_H1_R1.H3 :=
  OMA.Trades27.certificate
