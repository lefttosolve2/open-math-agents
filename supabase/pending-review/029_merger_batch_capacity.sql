-- Apply only after 028, on the dedicated writer database. No grants are widened.
-- Code defaults stay at 32; a maintainer opts into larger expiring batches.
begin;
create or replace function merger_handoff.max_batch_width()
returns integer language sql immutable as $$ select 384; $$;
revoke execute on function merger_handoff.max_batch_width() from public;

create or replace function merger_handoff.pending(batch_width integer)
returns setof merger_handoff.review language sql stable set search_path = merger_handoff, pg_catalog as $$
    select * from (
        select distinct on (path) * from review where disposition is null order by path, pr, id
    ) eligible order by pr, id limit greatest(0, least(batch_width, 384));
$$;

create or replace function merger_handoff.stage(plan jsonb)
returns boolean language plpgsql set search_path = merger_handoff, pg_catalog as $$
declare
    proposed attempt := jsonb_populate_record(null::attempt, plan);
    last_attempt timestamptz;
    member_count integer;
begin
    select greatest(attempted_at, settled_at) into last_attempt from publisher where singleton for update;
    if last_attempt + interval '90 seconds' > clock_timestamp() or exists (select from attempt) then
        return false;
    end if;
    member_count := jsonb_array_length(proposed.members);
    if member_count is null or member_count not between 1 and 384 or
       proposed.members -> -1 ->> 'merge' is distinct from proposed.main_after then
        return false;
    end if;
    if not (select count(distinct r.pr) = member_count and count(distinct r.path) = member_count
                   and count(distinct m.merge) = member_count
              from jsonb_to_recordset(proposed.members) m(id bigint, head oid, merge oid)
              join review r on r.id = m.id and r.head = m.head and r.disposition is null
             where not exists (select from review older where older.path = r.path and older.disposition is null
                                   and (older.pr, older.id) < (r.pr, r.id))) then
        return false;
    end if;
    insert into attempt (main_before, main_after, journal_before, journal_after, owner_before, owner_after, members)
    values (proposed.main_before, proposed.main_after, proposed.journal_before, proposed.journal_after,
            proposed.owner_before, proposed.owner_after, proposed.members);
    update publisher set attempted_at = clock_timestamp() where singleton;
    return true;
end;
$$;


commit;
