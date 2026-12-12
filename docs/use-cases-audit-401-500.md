# Audit of use cases 401–500

Branch `cursor/use-cases-401-500`, based on the 301–400 catalogue (394 entries). Entries 1–394 were left unchanged. Each of the last 100 was checked against its cited source and against `data/status_overrides.json` and `proofs/`.

Counts: **100 OK**, **0 corrected**, **0 replaced**. The file has 494 entries.

## Method

- Every statement cited on the hero or a card was checked verbatim against the upstream source: google-deepmind/formal-conjectures `FormalConjectures/ErdosProblems/<n>.lean` (the same source the catalogue imports). All 100 statements match verbatim.
- `data/problems.yaml` from teorth/erdosproblems (fetched 2026-12-12) confirms all 100 problems are `status: open` upstream. None is solved, disproved, or Lean-proved there.
- `data/status_overrides.json`: none of the 100 ids appears as solved.
- `proofs/`: none of the 100 problems has a Lean proof in the repo.
- Source URLs: all 98 distinct erdosproblems.com pages return HTTP 200 (checked 2026-12-12).
- Prize figures: 40 problems carry a prize ($10000 down to $10); the other 60 carry none. Each matches `problems.yaml`.

## Per entry

401. `Erdos142.erdos_142.variants.isTheta` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: $10000.
402. `Erdos710.erdos_710` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: ₹2000.
403. `Erdos20.erdos_20` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: $1000.
404. `Erdos30.erdos_30` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: $1000.
405. `Erdos1191.erdos_1191.parts.i` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: $1000.
406. `Erdos592.erdos_592` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: $1000.
407. `Erdos687.erdos_687.parts.i` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: $1000.
408. `Erdos711.erdos_711.parts.i` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: ₹1000.
409. `Erdos1135.erdos_1135` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: $500.
410. `Erdos161.erdos_161.parts.i` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: $500.
411. `Erdos28.erdos_28` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: $500.
412. `Erdos713.erdos_713.parts.i` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: $500.
413. `Erdos39.erdos_39` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: $500.
414. `Erdos40.erdos_40` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: $500.
415. `Erdos41.erdos_41` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: $500.
416. `Erdos500.erdos_500` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: $500.
417. `Erdos564.erdos_564` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: $500.
418. `Erdos593.erdos_593` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: $500.
419. `Erdos66.erdos_66` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: $500.
420. `Erdos712.erdos_712` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: $500.
421. `Erdos52.erdos_52` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: $250.
422. `Erdos165.erdos_165` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: $250.
423. `Erdos18.erdos_18a` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: $250.
424. `Erdos77.erdos_77` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: $250.
425. `Erdos50.erdos_50` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: $250.
426. `Erdos78.erdos_78` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: $100.
427. `Erdos86.erdos_86` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: $100.
428. `Erdos99.erdos_99` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: $100.
429. `Erdos101.erdos_101` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: $100.
430. `Erdos1029.erdos_1029` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: $100.
431. `Erdos104.erdos_104` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: $100.
432. `Erdos120.erdos_120` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: $100.
433. `Erdos159.erdos_159` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: $100.
434. `Erdos241.erdos_241` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: $100.
435. `Erdos552.erdos_552.parts.i` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: $100.
436. `Erdos588.erdos_588` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: $100.
437. `Erdos32.erdos_32` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: $50.
438. `Erdos661.erdos_661` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: $50.
439. `Erdos1052.erdos_1052` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: $10.
440. `Erdos470.erdos_470.parts.i` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: $10.
441. `Erdos423.erdos_423` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
442. `Erdos686.erdos_686` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
443. `Erdos342.erdos_342.parts.i` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
444. `Erdos352.erdos_352` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
445. `Erdos396.erdos_396` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
446. `Erdos545.erdos_545` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
447. `Erdos82.erdos_82` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
448. `Erdos872.erdos_872.parts.i` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
449. `Erdos951.erdos_951` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
450. `Erdos963.erdos_963.parts.i` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
451. `Erdos1013.erdos_1013.parts.i` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
452. `Erdos1062.erdos_1062.parts.ii` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
453. `Erdos1063.erdos_1063.better_upper` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
454. `Erdos1152.erdos_1152` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
455. `Erdos1183.erdos_1183.parts.iii` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
456. `Erdos12.erdos_12.parts.iii` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
457. `Erdos1201.erdos_1201` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
458. `Erdos124.erdos124.ne_zero` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
459. `Erdos203.erdos_203` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
460. `Erdos233.erdos_233` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
461. `Erdos238.erdos_238` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
462. `Erdos243.erdos_243` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
463. `Erdos264.erdos_264.parts.ii` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
464. `Erdos279.erdos_279` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
465. `Erdos312.erdos_312` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
466. `Erdos326.erdos_326` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
467. `Erdos354.erdos_354.parts.ii` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
468. `Erdos357.erdos_357.parts.ii.bigO_version_symm` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
469. `Erdos386.erdos_386` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
470. `Erdos388.erdos_388` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
471. `Erdos400.erdos_400.parts.i` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
472. `Erdos503.erdos_503` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
473. `Erdos536.erdos_536` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
474. `Erdos561.erdos_561` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
475. `Erdos65.erdos_65.parts.ii` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
476. `Erdos675.erdos_675.parts.ii` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
477. `Erdos749.erdos_749` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
478. `Erdos75.erdos_75` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
479. `Erdos773.erdos_773` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
480. `Erdos786.erdos_786.parts.ii` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
481. `Erdos810.erdos_810` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
482. `Erdos931.erdos_931` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
483. `Erdos932.erdos_932` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
484. `Erdos935.erdos_935.parts.i` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
485. `Erdos942.erdos_942` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
486. `Erdos979.erdos_979` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
487. `Erdos983.erdos_983.parts.ii` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
488. `Erdos1002.erdos_1002` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
489. `Erdos1004.erdos_1004` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
490. `Erdos1030.erdos_1030` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
491. `Erdos1035.erdos_1035` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
492. `Erdos1056.erdos_1056` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
493. `Erdos1060.erdos_1060.parts.i` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
494. `Erdos1070.erdos_1070.parts.i` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
495. `Erdos1075.erdos_1075` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
496. `Erdos11.erdos_11` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
497. `Erdos1100.erdos_1100.parts.iii` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
498. `Erdos1110.erdos_1110` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
499. `Erdos1111.erdos_1111` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
500. `Erdos1132.erdos_1132.parts.i` — **OK**. Statement matches the cited erdosproblems.com page (formal-conjectures upstream, verbatim). Not proved in `proofs/` and not solved in `status_overrides.json`. Prize: none.
