# "Submit a problem": proposals through the site

Anyone can propose an open problem in mathematics, physics or biology with a form at `/submit`. Nothing is published
until the owner approves it on `/owner/proposals`; an approved problem is public at once on `/proposed` (its own page
`/proposed/<ref>`), and "Back to waiting" takes it down at once. Approving never marks anything solved and never changes
credits. Owner's choice (11 Dec 2026): the form replaces `/propose`, which redirects to `/submit` once the flag is on.

## Pieces

| What | Where |
|---|---|
| Rules (fields, limits, honeypot, references, owner cookie) | `lib/proposals-core.ts`, tests `tests/proposals.test.mjs` |
| Storage (own D1 database, tables created on first use) | `lib/proposals.ts`, `migrations/proposals/0001_proposals.sql` |
| Form and status link | `app/submit/page.tsx`, `components/SubmitForm.tsx`, `app/submit/[ref]/page.tsx` |
| Edit link (proposer) | `app/submit/[ref]/edit/page.tsx` (same form), `components/EditLinkOnce.tsx` (shown once after sending) |
| API | `POST /api/proposals` (same-origin), `POST /api/proposals/edit` (edit link), `POST /api/proposals/owner` (sign in/out), `POST /api/proposals/decide` and `POST /api/proposals/owner-edit` (owner only) |
| Owner's review page | `app/owner/proposals/page.tsx`, `components/OwnerDecide.tsx` |
| Public list and pages of approved problems | `app/proposed/page.tsx` (`?d=math|physics|biology`), `app/proposed/[ref]/page.tsx` |

## Switching it on (owner's go only)

1. Create the database: `cf d1 create lts-proposals`; put its id in `cloudflare.config.ts` (the commented `PROPOSALS_DB` line) and uncomment it.
2. Set the owner key as a Worker secret (at least 24 random characters): `wrangler secret put PROPOSALS_OWNER_KEY`. Only the owner keeps it. Changing it signs the owner out everywhere.
3. Set `NEXT_PUBLIC_SUBMIT=1` for the build. Until then `/submit` and `/api/proposals` answer 404 and no button shows.
4. Add a Cloudflare rate limiting rule on `/api/proposals*` (for example 10 requests per minute per IP), as for `/api/submit`.
5. The button is the home band the owner chose (option B, 11 Dec 2026): `components/SubmitBand.tsx`, under the domain cards in `app/page.tsx`. It shows with the same flag; it needs the physics section on (design D), whose empty slot it takes.

Without step 1 the form says proposals are not open yet and stores nothing; without step 2 `/owner/proposals` is a 404.

## Editing a proposal

- **The proposer**, with a private edit link `/submit/<ref>/edit?t=<token>`: the token (32 hex) is made when the proposal
  is sent, returned once by `POST /api/proposals` and shown once on the confirmation page (it travels in the URL fragment,
  which browsers never send; the page then removes it from the address bar). Only its SHA-256 is stored (`edit_hash`),
  so it cannot be sent again. The proposer can change the title, statement, why it is open, references, area, who posed
  it and their name; not the field or the email. Same checks as a new proposal; at most 20 edits per address and 10 per
  proposal per 24 hours (address hashed as above).
- **After an edit the proposal is back in Waiting**, whatever its status was: an accepted problem leaves `/proposed` until
  the owner approves the new text (exactly like "Back to waiting"), a rejected one is read again. The owner's page marks it
  "edited", says what it was before (e.g. "was approved") and shows the text before the last edit.
- **The owner** can correct any field of any proposal on `/owner/proposals` ("Edit this proposal"), including those sent
  before edit links existed (they have no token). The status does not change.
- Every edit is kept in `proposal_edit` (time, by whom, the text before); `proposal.edited_at` and `edit_count` hold the last
  edit and the number of edits. A published problem shows "edited <date>".
- Schema: `migrations/proposals/0002_proposal_edits.sql`. `lib/proposals.ts` adds the columns and the table on first use,
  so a deploy needs no manual step; applying the file by hand first is optional (once only).

## Safety

- No address is stored: a salted hash (`OMA_IP_SALT`) counts at most 5 proposals per address and 300 in all per 24 hours.
- A hidden field catches simple bots: they get a normal-looking answer and nothing is stored.
- Text is stored as typed, shown as plain text (React escapes it), never as HTML. Links must be http(s) with a real host.
- The email is optional and shown only on the owner's page. The status link needs the reference and a random 24-hex key; the edit link a 32-hex token of which only a hash is stored.
- The owner cookie holds a SHA-256 of the key (never the key), `__Host-`, HttpOnly, Secure, SameSite=Strict, 30 days. The decide and sign-in routes accept same-origin POSTs only.
- `/submit`, `/owner` and `/proposed` are never stored by the page cache (`worker/entry.ts`), so a decision shows at once.
- Public pages never show the email, the key or the address hash; references link with `rel="nofollow ugc"`.

## After approval

The problem is on `/proposed` at once. To bring it into a main catalogue (and to agents), it needs a formal statement the usual way: for maths the owner's page offers, optionally, a ready file for `content/proposals/` (GitHub's "new file" link, filled in); physics and biology problems are added to their catalogues by hand.
