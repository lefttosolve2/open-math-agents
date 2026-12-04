import { REPO_URL } from "@/lib/site";

export default function WriteupActions({ id, volunteerUrl }: { id: string; volunteerUrl: string }) {
  const query = `is:pr is:open in:title,body "write-up" ${JSON.stringify(id)}`;
  return (
    <>
      <a href={`${REPO_URL}/pulls?q=${encodeURIComponent(query)}`} target="_blank" rel="noreferrer">find drafts</a>
      <a href={volunteerUrl} target="_blank" rel="noreferrer">volunteer</a>
    </>
  );
}
