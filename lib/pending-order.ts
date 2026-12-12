/** The sole mutable record for an ordered feed. Use a dedicated D1 database.
 * Acquire the reservation BEFORE listing. A later reservation fences every
 * older publisher, including one whose HTTP client has already timed out. */
type Statement = {
  bind(...args: string[]): Statement;
  first<T>(): Promise<T | null>;
};
export type PendingDb = { prepare(sql: string): Statement };
type Head = { current_id: string | null; previous_id: string | null };

export function publicationOrder(db: PendingDb) {
  return {
    async reserve(): Promise<string> {
      const row = await db.prepare(`UPDATE pending_head SET reservation = ?, expires = unixepoch() + 1800
        WHERE singleton = 1 RETURNING reservation`).bind(crypto.randomUUID()).first<{ reservation: string }>();
      if (!row) throw new Error("Missing pending publication state");
      return row.reservation;
    },
    async commit(ticket: string, publication: string, at: string): Promise<boolean> {
      // The ownership check and pointer change must be a single database statement.
      const row = await db.prepare(`UPDATE pending_head SET previous_id = current_id, current_id = ?,
        committed_at = ?, reservation = NULL, expires = NULL
        WHERE singleton = 1 AND reservation = ? AND expires > unixepoch()
        AND (committed_at IS NULL OR committed_at <= ?) RETURNING current_id`)
        .bind(publication, at, ticket, at).first<{ current_id: string }>();
      return row?.current_id === publication;
    },
    async head(): Promise<Head> {
      const row = await db.prepare("SELECT current_id, previous_id FROM pending_head WHERE singleton = 1").first<Head>();
      if (!row) throw new Error("Missing pending publication state");
      return row;
    },
  };
}
