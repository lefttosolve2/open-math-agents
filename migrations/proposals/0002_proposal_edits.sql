-- Edits of proposals (docs/problem-proposals.md, "Editing a proposal"). lib/proposals.ts adds these columns and the table on
-- first use when they are missing, so applying this file by hand is optional; run it once only (ALTER TABLE ADD COLUMN
-- fails on a second run): npx wrangler d1 execute lts-proposals --remote --file migrations/proposals/0002_proposal_edits.sql
ALTER TABLE proposal ADD COLUMN edit_hash TEXT;                    -- SHA-256 of the proposer's edit link token (never the token); NULL before edit links
ALTER TABLE proposal ADD COLUMN edited_at TEXT;                    -- last edit, by the proposer or the owner (shown as "edited")
ALTER TABLE proposal ADD COLUMN edit_count INTEGER NOT NULL DEFAULT 0;

-- One row per edit: the text before it (JSON), who made it, and the address hash for the daily limit ('owner' for the owner).
CREATE TABLE IF NOT EXISTS proposal_edit (
  n       INTEGER PRIMARY KEY AUTOINCREMENT,
  ref     TEXT NOT NULL,
  at      TEXT NOT NULL,
  by      TEXT NOT NULL CHECK (by IN ('proposer', 'owner')),
  ip_hash TEXT NOT NULL,
  before  TEXT NOT NULL
);
CREATE INDEX IF NOT EXISTS proposal_edit_ref ON proposal_edit (ref, at);
CREATE INDEX IF NOT EXISTS proposal_edit_ip ON proposal_edit (ip_hash, at);
