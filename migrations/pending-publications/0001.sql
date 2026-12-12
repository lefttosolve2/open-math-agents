-- Optional dedicated D1 binding. Never apply to the submissions or catalogue database.
CREATE TABLE IF NOT EXISTS pending_head (
  singleton INTEGER PRIMARY KEY CHECK (singleton = 1),
  reservation TEXT,
  expires INTEGER,
  current_id TEXT,
  previous_id TEXT,
  committed_at TEXT
);
INSERT OR IGNORE INTO pending_head (singleton) VALUES (1);
