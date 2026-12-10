# Five-lane review increment

Use [the existing reviewer entry point](../../START-HERE.md) to start the site. This increment adds the detached public-history census and makes the pinned outcome watermark and exact comparison sources visible on the native site.

## Reproduce the public census

Run from the `contribution-points` directory with Python 3.11 or newer. The existing builder verifies the receipt chain, the separately retained extension and the paired Git interval before the census reads the detached database.

```bash
umask 077
work=$(mktemp -d)
python3 -B team-history/rebuild.py "$work/history.sqlite" > "$work/build.json"
digest=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["sha256"])' "$work/build.json")
python3 -B team-review/five-lane/audit_public_history.py \
  --db "$work/history.sqlite" --db-sha256 "$digest" \
  --snapshot team-history/SNAPSHOT.json \
  --register review-guide/activation-review/CATEGORY-QUALIFICATION.tsv > "$work/census.json"
(cd team-review/five-lane && python3 -B -m unittest -v test_audit_public_history.py)
```

A passing census verifies scoped evidence counts and public reference joins. It assigns no credit, entitlement or price. The receipt prefix (79,263) and its separately verified extension (79,271) have distinct cutoffs. The newest retained published outcome creation is 20:18:24 UTC on 10 December 2026. A missing reference supplies no information about a balance.

## Read the category qualifications in sequence

The earlier [Category Replay](../../review-guide/CATEGORY-REPLAY.md) reported 17 bounded priced comparators, two recognition-only comparators and 33 abstentions at that checkpoint. The later [sealed category register](../../review-guide/activation-review/CATEGORY-QUALIFICATION.tsv) records 50 supported fictional base comparisons and two unpriced bases. The [current policy](../../review-guide/activation-review/SCORING-POLICY.md) identifies separately qualified fictional priced alternates for A10 and B06. These results refer to different test stages and inputs. Genuine historical pricing remains held.

## Review the upgraded history

Open `/points/reconstruction` for the outcome watermark and separately witnessed Git and receipt cuts. Select **Published outcomes** for the public primary handle and any explicitly reported contributors. Select **Measured comparisons** and search `E01-180410` for the verified 620 → 588 lexical observation and links to the two exact proof files. Checker comparability, incumbent eligibility, useful residual and genuine priority remain separate evidence requirements. The simulator links the rate-free E01 shortening and the distinct F03 zero residual on the measured catalogue path-alignment axis. Current Next and Previous links carry a continuation bound to the exact snapshot revision, view, filter and page. Existing numbered page links still work.

## Re-run the supplemental browser checks

Use the reviewed, isolated native harness and run the existing `native-site/qualify-integrated-launch.mjs` exercise before the supplemental checker. Its positional inputs are the staged native app, output directory, flag-on loopback origin, flag-off loopback origin, partial loopback origin with history and without the fictional reader, protected loopback gateway, password-file path, and engine (`webkit` or `chromium`). The output directory must be writable by the test sandbox. Every URL passed to the checker must use `http://127.0.0.1` with an explicit port.

```bash
node native-site/qualify-five-lane.mjs "$APP" "$RECEIPTS" "$ON" "$OFF" \
  "$PARTIAL" "$GATEWAY" "$PASSWORD_FILE" webkit normal
```

For the separate `history-unavailable` exercise, use an owned flag-on stage where the genuine history reader is unavailable and the signed fictional exercise is still current. The protected gateway and retained inputs stay private. The checker records its per-test browser observations without recording passwords.
